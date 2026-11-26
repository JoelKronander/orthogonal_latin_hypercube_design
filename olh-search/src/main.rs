//! Exhaustive search for orthogonal Latin hypercubes OLH(n, k).
//!
//! Definitions (identical to parallel-task.md):
//!   * levels: n odd  -> -(n-1)/2 .. (n-1)/2
//!             n even -> the odd integers -(n-1) .. (n-1)
//!   * c1 = the levels in increasing order (the fixed first column)
//!   * E  = all rearrangements of the levels orthogonal to c1, one per +/- pair
//!          (the representative has its first non-zero entry negative), in lexicographic order
//!   * graph on E: v ~ w  iff  v . w = 0
//!   * an OLH(n, k) with first column c1 is exactly a clique of size k-1.
//!
//! Two search modes:
//!   full : every vertex v is a root; candidates are the neighbours of v that come after v.
//!   d4   : only roots v that are the smallest of their images under row reversal and
//!          "swap the two columns" (see README); candidates w must have all their images >= v.
//!          Complete for existence; clique counts are recovered by orbit weights.
//!
//! No dependencies outside the Rust standard library.

use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

const MAXN: usize = 16;
const NP: usize = 8; // max number of row pairs
const MAXK: usize = 16; // clique sizes tracked: 1..=MAXK
const MAXDEPTH: usize = MAXK + 2; // recursion frames for the bitset clique search
const WDEN: u128 = 720720; // lcm(1..=16): orbit weights are stored as multiples of 1/WDEN

type Col = [i8; MAXN];
type QW = [u16; NP];

// ---------------------------------------------------------------------------------------------
// levels and column enumeration

fn levels(n: usize) -> Vec<i8> {
    let n = n as i32;
    if n % 2 == 1 {
        (0..n).map(|i| (i - (n - 1) / 2) as i8).collect()
    } else {
        (0..n).map(|i| (2 * i - (n - 1)) as i8).collect()
    }
}

#[derive(Clone)]
struct St {
    cur: Col,
    used: u32,
    dot: i32,
    sign_fixed: bool,
    pos: usize,
}

/// Depth-first enumeration of partial columns, levels tried in increasing order at every
/// position (so results come out in lexicographic order).  Only columns whose first non-zero
/// entry is negative are generated.  `f` is called on every state at depth `limit`.
fn expand<F: FnMut(&St)>(n: usize, lev: &[i8], st: &St, limit: usize, f: &mut F) {
    if st.pos == limit {
        f(st);
        return;
    }
    for (li, &l) in lev.iter().enumerate() {
        if (st.used >> li) & 1 == 1 {
            continue;
        }
        let mut sf = st.sign_fixed;
        if !sf {
            if l > 0 {
                continue;
            }
            if l < 0 {
                sf = true;
            }
        }
        let mut s2 = st.clone();
        s2.cur[st.pos] = l;
        s2.used |= 1 << li;
        s2.dot += lev[st.pos] as i32 * l as i32;
        s2.sign_fixed = sf;
        s2.pos += 1;
        expand(n, lev, &s2, limit, f);
    }
}

/// All sign-normalised columns orthogonal to c1, in lexicographic order.
fn enumerate_e(n: usize, lev: &[i8], threads: usize) -> Vec<Col> {
    let root = St { cur: [0; MAXN], used: 0, dot: 0, sign_fixed: false, pos: 0 };
    let mut prefixes: Vec<St> = Vec::new();
    expand(n, lev, &root, 2.min(n), &mut |s: &St| prefixes.push(s.clone()));
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<Vec<Col>>>> = Mutex::new(vec![None; prefixes.len()]);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| loop {
                let t = next.fetch_add(1, Ordering::Relaxed);
                if t >= prefixes.len() {
                    break;
                }
                let mut out: Vec<Col> = Vec::new();
                expand(n, lev, &prefixes[t], n, &mut |s: &St| {
                    if s.dot == 0 {
                        out.push(s.cur);
                    }
                });
                results.lock().unwrap()[t] = Some(out);
            });
        }
    });
    let mut e = Vec::new();
    for r in results.into_inner().unwrap() {
        e.extend(r.expect("missing enumeration chunk"));
    }
    e
}

fn dot(n: usize, a: &Col, b: &Col) -> i32 {
    (0..n).map(|r| a[r] as i32 * b[r] as i32).sum()
}

/// Flip the sign so that the first non-zero entry is negative.
fn normalize(n: usize, c: &mut Col) {
    for r in 0..n {
        if c[r] != 0 {
            if c[r] > 0 {
                for x in c.iter_mut().take(n) {
                    *x = -*x;
                }
            }
            return;
        }
    }
}

// ---------------------------------------------------------------------------------------------
// "structure of arrays" storage for the vectorised orthogonality test
//
// Rows are grouped in pairs (2k, 2k+1).  Plane k holds, for candidate j, the 16-bit word
// (x[2k] as byte) | (x[2k+1] as byte) << 8.  A query q is stored with each entry shifted by
// +maxlevel so that it is an unsigned byte; since every candidate x sums to zero,
// sum (q[r]+s) x[r] = q . x.  One `maddubs` then gives q'[2k] x[2k] + q'[2k+1] x[2k+1] for 32
// candidates at once.

struct Soa {
    np: usize,
    cap: usize,
    len: usize,
    buf: Vec<u16>,
}

impl Soa {
    fn new(np: usize) -> Soa {
        Soa { np, cap: 0, len: 0, buf: Vec::new() }
    }
    fn reset(&mut self, len: usize) {
        let need = (len + 63) & !31; // multiple of 32 and >= len + 32
        if need > self.cap {
            self.cap = need.max(self.cap * 2);
            self.buf = vec![0u16; self.np * self.cap];
        }
        self.len = len;
    }
    #[inline]
    fn set(&mut self, j: usize, c: &Col) {
        for k in 0..self.np {
            self.buf[k * self.cap + j] = (c[2 * k] as u8 as u16) | ((c[2 * k + 1] as u8 as u16) << 8);
        }
    }
    #[inline]
    fn copy_from(&mut self, src: &Soa, sj: usize, dj: usize) {
        for k in 0..self.np {
            self.buf[k * self.cap + dj] = src.buf[k * src.cap + sj];
        }
    }
}

type ScanFn = fn(&Soa, &QW, usize, &mut Vec<u32>);

/// Reference implementation: append every j in start..len with q . x_j = 0.
fn scan_scalar(soa: &Soa, q: &QW, start: usize, out: &mut Vec<u32>) {
    for j in start..soa.len {
        let mut acc = 0i32;
        for k in 0..soa.np {
            let d = soa.buf[k * soa.cap + j];
            let ql = (q[k] & 0xff) as i32;
            let qh = (q[k] >> 8) as i32;
            let dl = (d & 0xff) as u8 as i8 as i32;
            let dh = (d >> 8) as u8 as i8 as i32;
            acc += ql * dl + qh * dh;
        }
        if acc == 0 {
            out.push(j as u32);
        }
    }
}

type BitsFn = fn(&Soa, &QW, usize, &mut [u64]) -> u64;

/// Reference implementation of the bitset variant.
fn bits_scalar(soa: &Soa, q: &QW, start: usize, row: &mut [u64]) -> u64 {
    let mut tmp = Vec::new();
    scan_scalar(soa, q, start, &mut tmp);
    for &j in &tmp {
        row[j as usize >> 6] |= 1u64 << (j & 63);
    }
    tmp.len() as u64
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw")]
unsafe fn scan_avx512<const P: usize>(soa: &Soa, q: &QW, start: usize, out: &mut Vec<u32>) {
    let len = soa.len;
    if start >= len {
        return;
    }
    let cap = soa.cap;
    let base = soa.buf.as_ptr();
    let zero = _mm512_setzero_si512();
    let mut qb = [zero; P];
    for k in 0..P {
        qb[k] = _mm512_set1_epi16(q[k] as i16);
    }
    // worst case every candidate hits; +32 because each compress writes a full 16-lane vector
    out.reserve(len - start + 64);
    let out0 = out.as_mut_ptr();
    let mut dst = out0.add(out.len());
    let iota0 = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    let iota1 = _mm512_add_epi32(iota0, _mm512_set1_epi32(16));
    let mut j = start & !31;
    while j < len {
        let mut acc = _mm512_maddubs_epi16(qb[0], _mm512_loadu_si512(base.add(j) as *const _));
        for k in 1..P {
            let x = _mm512_loadu_si512(base.add(k * cap + j) as *const _);
            acc = _mm512_add_epi16(acc, _mm512_maddubs_epi16(qb[k], x));
        }
        let mut mask: u32 = _mm512_cmpeq_epi16_mask(acc, zero);
        if j < start {
            mask &= u32::MAX << (start - j);
        }
        if len - j < 32 {
            mask &= (1u32 << (len - j)) - 1;
        }
        let jb = _mm512_set1_epi32(j as i32);
        let lo = mask as u16;
        let hi = (mask >> 16) as u16;
        _mm512_storeu_si512(dst as *mut _, _mm512_maskz_compress_epi32(lo, _mm512_add_epi32(jb, iota0)));
        dst = dst.add(lo.count_ones() as usize);
        _mm512_storeu_si512(dst as *mut _, _mm512_maskz_compress_epi32(hi, _mm512_add_epi32(jb, iota1)));
        dst = dst.add(hi.count_ones() as usize);
        j += 32;
    }
    out.set_len(dst.offset_from(out0) as usize);
}

/// Same test, but the hits are OR-ed into a bitset row (bit j of `row`); returns the hit count.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw")]
unsafe fn bits_avx512<const P: usize>(soa: &Soa, q: &QW, start: usize, row: &mut [u64]) -> u64 {
    let len = soa.len;
    if start >= len {
        return 0;
    }
    assert!(row.len() * 64 >= len);
    let cap = soa.cap;
    let base = soa.buf.as_ptr();
    let zero = _mm512_setzero_si512();
    let mut qb = [zero; P];
    for k in 0..P {
        qb[k] = _mm512_set1_epi16(q[k] as i16);
    }
    let mut hits = 0u64;
    let mut j = start & !31;
    while j < len {
        let mut acc = _mm512_maddubs_epi16(qb[0], _mm512_loadu_si512(base.add(j) as *const _));
        for k in 1..P {
            let x = _mm512_loadu_si512(base.add(k * cap + j) as *const _);
            acc = _mm512_add_epi16(acc, _mm512_maddubs_epi16(qb[k], x));
        }
        let mut mask: u32 = _mm512_cmpeq_epi16_mask(acc, zero);
        if j < start {
            mask &= u32::MAX << (start - j);
        }
        if len - j < 32 {
            mask &= (1u32 << (len - j)) - 1;
        }
        *row.get_unchecked_mut(j >> 6) |= (mask as u64) << (j & 63);
        hits += mask.count_ones() as u64;
        j += 32;
    }
    hits
}

#[cfg(target_arch = "x86_64")]
fn bits_simd(soa: &Soa, q: &QW, start: usize, row: &mut [u64]) -> u64 {
    // Safety: only selected in main() after is_x86_feature_detected!("avx512bw").
    unsafe {
        match soa.np {
            2 => bits_avx512::<2>(soa, q, start, row),
            3 => bits_avx512::<3>(soa, q, start, row),
            4 => bits_avx512::<4>(soa, q, start, row),
            5 => bits_avx512::<5>(soa, q, start, row),
            6 => bits_avx512::<6>(soa, q, start, row),
            7 => bits_avx512::<7>(soa, q, start, row),
            8 => bits_avx512::<8>(soa, q, start, row),
            _ => bits_scalar(soa, q, start, row),
        }
    }
}

#[cfg(target_arch = "x86_64")]
fn scan_simd(soa: &Soa, q: &QW, start: usize, out: &mut Vec<u32>) {
    // Safety: only selected in main() after is_x86_feature_detected!("avx512bw").
    unsafe {
        match soa.np {
            2 => scan_avx512::<2>(soa, q, start, out),
            3 => scan_avx512::<3>(soa, q, start, out),
            4 => scan_avx512::<4>(soa, q, start, out),
            5 => scan_avx512::<5>(soa, q, start, out),
            6 => scan_avx512::<6>(soa, q, start, out),
            7 => scan_avx512::<7>(soa, q, start, out),
            8 => scan_avx512::<8>(soa, q, start, out),
            _ => scan_scalar(soa, q, start, out),
        }
    }
}

// ---------------------------------------------------------------------------------------------
// problem context

struct Ctx {
    n: usize,
    np: usize,
    lev: Vec<i8>,
    shift: i8,
    e: Vec<Col>,
    /// d4 mode: index of the smallest image of each vertex; full mode: the identity.
    key: Vec<u32>,
    /// E indices sorted by (key, index).
    order: Vec<u32>,
    /// E in `order`, in pair layout.
    osoa: Soa,
    /// positions (in `order`) of the root vertices.
    roots: Vec<u32>,
    d4: bool,
    scan: ScanFn,
    bits: BitsFn,
    save_size: usize,
    expand_from: usize,
}

impl Ctx {
    fn qwords(&self, c: &Col) -> QW {
        let mut q = [0u16; NP];
        for k in 0..self.np {
            let lo = (c[2 * k] + self.shift) as u8 as u16;
            let hi = if 2 * k + 1 < self.n { (c[2 * k + 1] + self.shift) as u8 as u16 } else { 0 };
            q[k] = lo | (hi << 8);
        }
        q
    }
    #[inline]
    fn rank(&self, l: i8) -> usize {
        let step = if self.n % 2 == 1 { 1 } else { 2 };
        ((l as i32 - self.lev[0] as i32) / step) as usize
    }
    /// Sort the rows so that sigma * a is increasing and read x in that order.
    fn resort(&self, a: &Col, sigma: i8, x: &Col) -> Col {
        let mut out = [0i8; MAXN];
        for r in 0..self.n {
            let t = self.rank(a[r]);
            let t = if sigma > 0 { t } else { self.n - 1 - t };
            out[t] = x[r];
        }
        out
    }
    fn find(&self, mut c: Col) -> u32 {
        normalize(self.n, &mut c);
        self.e.binary_search(&c).expect("image of a column is not in E") as u32
    }
    fn c1(&self) -> Col {
        let mut c = [0i8; MAXN];
        c[..self.n].copy_from_slice(&self.lev);
        c
    }
    /// The four images of vertex i under (reverse rows) x (swap with c1), as E indices.
    fn images(&self, i: usize) -> [u32; 4] {
        let c1 = self.c1();
        let w = self.e[i];
        [
            i as u32,
            self.find(self.resort(&c1, -1, &w)),
            self.find(self.resort(&w, 1, &c1)),
            self.find(self.resort(&w, -1, &c1)),
        ]
    }
    fn anchored(&self, sorted: &[u32]) -> bool {
        let v = sorted[0];
        self.key[v as usize] == v && sorted.iter().all(|&w| self.key[w as usize] >= v)
    }
    /// All "c1 first" forms of the design c1 + clique: for each column a and each sign, sort the
    /// rows by sigma * a and read off the other columns.  Returns (number of distinct forms,
    /// number of those that the d4 search would find).
    fn orbit(&self, clique: &[u32]) -> (usize, usize) {
        let mut cols: Vec<Col> = vec![self.c1()];
        cols.extend(clique.iter().map(|&i| self.e[i as usize]));
        let mut forms: Vec<Vec<u32>> = Vec::with_capacity(2 * cols.len());
        for ai in 0..cols.len() {
            for sigma in [1i8, -1] {
                let mut f: Vec<u32> = (0..cols.len())
                    .filter(|&xi| xi != ai)
                    .map(|xi| self.find(self.resort(&cols[ai], sigma, &cols[xi])))
                    .collect();
                f.sort_unstable();
                forms.push(f);
            }
        }
        let mut own = clique.to_vec();
        own.sort_unstable();
        assert!(forms[0] == own, "identity form differs from the clique");
        forms.sort();
        forms.dedup();
        let anchored = forms.iter().filter(|f| self.anchored(f)).count();
        assert!(self.anchored(&own), "clique found by d4 search is not anchored");
        (forms.len(), anchored)
    }
}

// ---------------------------------------------------------------------------------------------
// per-thread search state

#[derive(Clone)]
struct Stats {
    roots: u64,
    cnt: [u64; MAXK + 1],
    wsum: [u128; MAXK + 1],
    pairs: u64,
    max_m: u64,
    max_d: u64,
}

impl Stats {
    fn new() -> Stats {
        Stats { roots: 0, cnt: [0; MAXK + 1], wsum: [0; MAXK + 1], pairs: 0, max_m: 0, max_d: 0 }
    }
    fn add(&mut self, o: &Stats) {
        self.roots += o.roots;
        for s in 0..=MAXK {
            self.cnt[s] += o.cnt[s];
            self.wsum[s] += o.wsum[s];
        }
        self.pairs += o.pairs;
        self.max_m = self.max_m.max(o.max_m);
        self.max_d = self.max_d.max(o.max_d);
    }
}

struct Search<'a> {
    ctx: &'a Ctx,
    st: Stats,
    saved: Vec<Vec<u32>>,
    hits: Vec<u32>,
    cidx: Vec<u32>,
    cq: Vec<QW>,
    csoa: Soa,
    adj: Vec<u32>,
    lsoa: Soa,
    nb: Vec<u64>,
    stack: Vec<u64>,
    words: usize,
    path: Vec<u32>,
    vi: u32,
    wi: u32,
    visit_min: usize,
}

impl<'a> Search<'a> {
    fn new(ctx: &'a Ctx) -> Search<'a> {
        let visit_min = ctx.save_size.min(if ctx.d4 { ctx.expand_from } else { usize::MAX });
        Search {
            ctx,
            st: Stats::new(),
            saved: Vec::new(),
            hits: Vec::new(),
            cidx: Vec::new(),
            cq: Vec::new(),
            csoa: Soa::new(ctx.np),
            adj: Vec::new(),
            lsoa: Soa::new(ctx.np),
            nb: Vec::new(),
            stack: Vec::new(),
            words: 0,
            path: Vec::new(),
            vi: 0,
            wi: 0,
            visit_min,
        }
    }

    /// Called for every clique (given as E indices) of size >= visit_min.
    fn visit(&mut self, clique: &[u32]) {
        let ctx = self.ctx;
        let size = clique.len();
        if size >= ctx.save_size {
            // independent re-check with plain integer arithmetic
            let c1 = ctx.c1();
            for (a, &x) in clique.iter().enumerate() {
                assert!(dot(ctx.n, &c1, &ctx.e[x as usize]) == 0);
                for &y in &clique[a + 1..] {
                    assert!(dot(ctx.n, &ctx.e[x as usize], &ctx.e[y as usize]) == 0, "bad clique");
                }
            }
            self.saved.push(clique.to_vec());
        }
        if ctx.d4 && size >= ctx.expand_from {
            let (forms, anchored) = ctx.orbit(clique);
            self.st.wsum[size] += WDEN * forms as u128 / anchored as u128;
        }
    }

    fn visit_path(&mut self) {
        let mut k: Vec<u32> = Vec::with_capacity(2 + self.path.len());
        k.push(self.vi);
        k.push(self.wi);
        for &a in &self.path {
            k.push(self.cidx[self.adj[a as usize] as usize]);
        }
        self.visit(&k);
    }

    /// Frame `level` of `stack` holds the common later neighbours (inside the current
    /// second-level set) of the clique so far; each member extends the clique to `size` vertices.
    fn rec(&mut self, level: usize, size: usize) {
        let w = self.words;
        assert!(level + 1 < MAXDEPTH);
        for wd in 0..w {
            let mut bits = self.stack[level * w + wd];
            while bits != 0 {
                let c = wd * 64 + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                self.st.cnt[size.min(MAXK)] += 1;
                self.path.push(c as u32);
                if size >= self.visit_min {
                    self.visit_path();
                }
                let mut any = 0u64;
                for t in 0..w {
                    let x = self.stack[level * w + t] & self.nb[c * w + t];
                    self.stack[(level + 1) * w + t] = x;
                    any |= x;
                }
                if any != 0 {
                    self.rec(level + 1, size + 1);
                }
                self.path.pop();
            }
        }
    }

    fn process_root(&mut self, ri: usize) {
        let ctx = self.ctx;
        let scan = ctx.scan;
        let bits = ctx.bits;
        let p = ctx.roots[ri] as usize;
        let vi = ctx.order[p];
        self.vi = vi;
        let qv = ctx.qwords(&ctx.e[vi as usize]);

        // level 1: C = eligible later neighbours of v
        self.hits.clear();
        scan(&ctx.osoa, &qv, p + 1, &mut self.hits);
        let m = self.hits.len();
        self.st.roots += 1;
        self.st.cnt[1] += 1;
        self.st.cnt[2] += m as u64;
        self.st.pairs += (ctx.osoa.len - p - 1) as u64;
        self.st.max_m = self.st.max_m.max(m as u64);
        self.cidx.clear();
        self.cq.clear();
        self.csoa.reset(m);
        for j in 0..m {
            let pos = self.hits[j] as usize;
            let ei = ctx.order[pos];
            self.cidx.push(ei);
            self.cq.push(ctx.qwords(&ctx.e[ei as usize]));
            self.csoa.copy_from(&ctx.osoa, pos, j);
        }
        if self.visit_min <= 2 {
            for j in 0..m {
                let k = [vi, self.cidx[j]];
                self.visit(&k);
            }
        }

        // level 2: for each w in C, L = later neighbours of w inside C
        for w in 0..m {
            self.adj.clear();
            let q = self.cq[w];
            scan(&self.csoa, &q, w + 1, &mut self.adj);
            let d = self.adj.len();
            self.st.cnt[3] += d as u64;
            self.st.pairs += (m - w - 1) as u64;
            self.st.max_d = self.st.max_d.max(d as u64);
            self.wi = self.cidx[w];
            if self.visit_min <= 3 {
                for a in 0..d {
                    let k = [vi, self.wi, self.cidx[self.adj[a] as usize]];
                    self.visit(&k);
                }
            }
            if d < 2 {
                continue;
            }
            // level 3: adjacency inside L as bitsets (later neighbours only)
            let words = (d + 63) / 64;
            self.words = words;
            self.lsoa.reset(d);
            for a in 0..d {
                self.lsoa.copy_from(&self.csoa, self.adj[a] as usize, a);
            }
            self.nb.clear();
            self.nb.resize(d * words, 0);
            let mut local_edges = 0u64;
            for a in 0..d - 1 {
                let q = self.cq[self.adj[a] as usize];
                local_edges += bits(&self.lsoa, &q, a + 1, &mut self.nb[a * words..(a + 1) * words]);
                self.st.pairs += (d - a - 1) as u64;
            }
            self.st.cnt[4] += local_edges;
            if local_edges < 3 && self.visit_min > 4 {
                continue; // no triangle inside L, so nothing of size >= 5
            }
            // deeper levels on the bitsets
            if self.stack.len() < MAXDEPTH * words {
                self.stack.resize(MAXDEPTH * words, 0);
            }
            for a in 0..d - 1 {
                for wd in 0..words {
                    let mut abits = self.nb[a * words + wd];
                    while abits != 0 {
                        let b = wd * 64 + abits.trailing_zeros() as usize;
                        abits &= abits - 1;
                        self.path.clear();
                        self.path.push(a as u32);
                        self.path.push(b as u32);
                        if self.visit_min <= 4 {
                            self.visit_path();
                        }
                        let mut any = 0u64;
                        for t in 0..words {
                            let x = self.nb[a * words + t] & self.nb[b * words + t];
                            self.stack[t] = x;
                            any |= x;
                        }
                        if any != 0 {
                            self.rec(0, 5);
                        }
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// checkpoint log

fn block_line(b: usize, s: &Stats, secs: f64) -> String {
    let mut line = format!("B {} {} {} {} {} {:.3}", b, s.roots, s.pairs, s.max_m, s.max_d, secs);
    for k in 1..=MAXK {
        line.push_str(&format!(" {}", s.cnt[k]));
    }
    for k in 1..=MAXK {
        line.push_str(&format!(" {}", s.wsum[k]));
    }
    line
}

fn parse_block_line(line: &str) -> Option<(usize, Stats, f64)> {
    let f: Vec<&str> = line.split_whitespace().collect();
    if f.len() != 7 + 2 * MAXK || f[0] != "B" {
        return None;
    }
    let mut s = Stats::new();
    let b = f[1].parse().ok()?;
    s.roots = f[2].parse().ok()?;
    s.pairs = f[3].parse().ok()?;
    s.max_m = f[4].parse().ok()?;
    s.max_d = f[5].parse().ok()?;
    let secs = f[6].parse().ok()?;
    for k in 1..=MAXK {
        s.cnt[k] = f[6 + k].parse().ok()?;
        s.wsum[k] = f[6 + MAXK + k].parse().ok()?;
    }
    Some((b, s, secs))
}

fn clique_line(k: &[u32]) -> String {
    let mut s = format!("K {}", k.len());
    let mut sorted = k.to_vec();
    sorted.sort_unstable();
    for x in sorted {
        s.push_str(&format!(" {}", x));
    }
    s
}

// ---------------------------------------------------------------------------------------------

fn usage() -> ! {
    eprintln!(
        "usage: olh-search <n> [--mode full|d4] [--threads T] [--block B] [--checkpoint FILE]\n\
         \x20                 [--time-limit SECS] [--sample S] [--scalar] [--save-size K]\n\
         \x20                 [--expand-from K] [--design-out FILE]\n\
         \x20      olh-search <n> --dump-cliques FILE.cliques OUT.txt"
    );
    std::process::exit(2);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        usage();
    }
    let n: usize = args[1].parse().unwrap_or_else(|_| usage());
    assert!((4..=MAXN).contains(&n), "n must be between 4 and {}", MAXN);
    let mut d4 = false;
    let mut threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(1);
    let mut block = 256usize;
    let mut checkpoint: Option<String> = None;
    let mut time_limit = f64::INFINITY;
    let mut sample = 1usize;
    let mut force_scalar = false;
    let mut save_size = usize::MAX;
    let mut expand_from = 7usize;
    let mut design_out: Option<String> = None;
    let mut dump: Option<(String, String)> = None;
    let mut i = 2;
    while i < args.len() {
        let val = |i: usize| -> &str { args.get(i + 1).map(|s| s.as_str()).unwrap_or_else(|| usage()) };
        match args[i].as_str() {
            "--mode" => {
                d4 = match val(i) {
                    "full" => false,
                    "d4" => true,
                    _ => usage(),
                };
                i += 1;
            }
            "--threads" => {
                threads = val(i).parse().unwrap_or_else(|_| usage());
                i += 1;
            }
            "--block" => {
                block = val(i).parse().unwrap_or_else(|_| usage());
                i += 1;
            }
            "--checkpoint" => {
                checkpoint = Some(val(i).to_string());
                i += 1;
            }
            "--time-limit" => {
                time_limit = val(i).parse().unwrap_or_else(|_| usage());
                i += 1;
            }
            "--sample" => {
                sample = val(i).parse().unwrap_or_else(|_| usage());
                i += 1;
            }
            "--scalar" => force_scalar = true,
            "--save-size" => {
                save_size = val(i).parse().unwrap_or_else(|_| usage());
                i += 1;
            }
            "--expand-from" => {
                expand_from = val(i).parse().unwrap_or_else(|_| usage());
                i += 1;
            }
            "--dump-cliques" => {
                dump = Some((val(i).to_string(), args.get(i + 2).cloned().unwrap_or_else(|| usage())));
                i += 2;
            }
            "--design-out" => {
                design_out = Some(val(i).to_string());
                i += 1;
            }
            _ => usage(),
        }
        i += 1;
    }
    assert!(threads >= 1 && block >= 1 && sample >= 1 && save_size >= 2 && expand_from >= 2);

    let t0 = Instant::now();
    let lev = levels(n);
    let np = (n + 1) / 2;
    let e = enumerate_e(n, &lev, threads);
    assert!(e.len() < u32::MAX as usize);
    // self-checks on E
    let mut c1 = [0i8; MAXN];
    c1[..n].copy_from_slice(&lev);
    for (idx, c) in e.iter().enumerate() {
        let mut sorted: Vec<i8> = c[..n].to_vec();
        sorted.sort_unstable();
        assert!(sorted == lev, "not a rearrangement of the levels");
        assert!(dot(n, &c1, c) == 0, "not orthogonal to c1");
        assert!(c[n..].iter().all(|&x| x == 0));
        let mut norm = *c;
        normalize(n, &mut norm);
        assert!(norm == *c, "not sign-normalised");
        if idx > 0 {
            assert!(e[idx - 1] < *c, "E is not strictly increasing");
        }
    }
    println!("n = {}  levels = {:?}", n, lev);
    println!("|E| = {}   (columns orthogonal to c1, one per +/- pair)   [{:.1}s]", e.len(), t0.elapsed().as_secs_f64());

    // Utility mode (no search): turn a FILE.cliques list of E indices into explicit designs,
    // n rows each (c1 first), separated by blank lines.
    if let Some((input, output)) = dump {
        let mut f = File::create(&output).unwrap();
        let mut count = 0;
        for line in BufReader::new(File::open(&input).unwrap()).lines() {
            let line = line.unwrap();
            let t: Vec<&str> = line.split_whitespace().collect();
            if t.len() < 3 || t[0] != "K" {
                continue;
            }
            let idx: Vec<usize> = t[2..].iter().map(|x| x.parse().unwrap()).collect();
            assert!(idx.len() == t[1].parse::<usize>().unwrap());
            for r in 0..n {
                let mut row = format!("{}", lev[r]);
                for &x in &idx {
                    row.push_str(&format!(" {}", e[x][r]));
                }
                writeln!(f, "{}", row).unwrap();
            }
            writeln!(f).unwrap();
            count += 1;
        }
        println!("wrote {} designs to {}", count, output);
        return;
    }

    #[allow(unused_mut)]
    let mut scan: ScanFn = scan_scalar;
    #[allow(unused_mut)]
    let mut bits: BitsFn = bits_scalar;
    let mut kernel = "scalar";
    #[cfg(target_arch = "x86_64")]
    if !force_scalar && is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512bw") {
        scan = scan_simd;
        bits = bits_simd;
        kernel = "avx512";
    }
    let _ = force_scalar;

    let mut ctx = Ctx {
        n,
        np,
        shift: lev[n - 1],
        lev,
        key: (0..e.len() as u32).collect(),
        order: (0..e.len() as u32).collect(),
        e,
        osoa: Soa::new(np),
        roots: Vec::new(),
        d4,
        scan,
        bits,
        save_size,
        expand_from,
    };
    let ne = ctx.e.len();

    if d4 {
        // key[i] = smallest index among the four images of i
        let mut key = vec![0u32; ne];
        let chunk = (ne + threads - 1) / threads.max(1);
        if ne > 0 {
            std::thread::scope(|sc| {
                for (t, part) in key.chunks_mut(chunk).enumerate() {
                    let ctx = &ctx;
                    sc.spawn(move || {
                        for (o, k) in part.iter_mut().enumerate() {
                            *k = *ctx.images(t * chunk + o).iter().min().unwrap();
                        }
                    });
                }
            });
        }
        for i in 0..ne {
            let k = key[i] as usize;
            assert!(k <= i && key[k] as usize == k, "image orbits are inconsistent");
        }
        ctx.key = key;
        let key = &ctx.key;
        ctx.order.sort_unstable_by_key(|&i| (key[i as usize], i));
    }
    ctx.osoa.reset(ne);
    for p in 0..ne {
        let c = ctx.e[ctx.order[p] as usize];
        ctx.osoa.set(p, &c);
    }
    ctx.roots = (0..ne as u32).filter(|&p| ctx.key[ctx.order[p as usize] as usize] == ctx.order[p as usize]).collect();
    let nroots = ctx.roots.len();
    println!(
        "mode = {}  roots = {}  kernel = {}  threads = {}  block = {}   [{:.1}s]",
        if d4 { "d4" } else { "full" },
        nroots,
        kernel,
        threads,
        block,
        t0.elapsed().as_secs_f64()
    );

    // kernel self-test against the scalar reference
    {
        let mut a = Vec::new();
        let mut b = Vec::new();
        let mut x = 0x9E3779B97F4A7C15u64;
        for _ in 0..if ne > 0 { 64 } else { 0 } {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let p = (x % ne as u64) as usize;
            let q = ctx.qwords(&ctx.e[ctx.order[p] as usize]);
            let start = (x >> 32) as usize % (p + 1);
            a.clear();
            b.clear();
            (ctx.scan)(&ctx.osoa, &q, start, &mut a);
            scan_scalar(&ctx.osoa, &q, start, &mut b);
            assert!(a == b, "vector kernel disagrees with the scalar reference");
            let mut ra = vec![0u64; ne / 64 + 1];
            let mut rb = vec![0u64; ne / 64 + 1];
            let ha = (ctx.bits)(&ctx.osoa, &q, start, &mut ra);
            let hb = bits_scalar(&ctx.osoa, &q, start, &mut rb);
            assert!(ra == rb && ha == hb && ha == a.len() as u64, "bitset kernel disagrees with the scalar reference");
            for &j in a.iter().take(50) {
                assert!(dot(n, &ctx.e[ctx.order[p] as usize], &ctx.e[ctx.order[j as usize] as usize]) == 0);
            }
        }
    }

    let nblocks = (nroots + block - 1) / block;
    let header = format!(
        "# olh-search v1 n={} E={} mode={} roots={} block={} save_size={} expand_from={}",
        n,
        ne,
        if d4 { "d4" } else { "full" },
        nroots,
        block,
        if save_size == usize::MAX { 0 } else { save_size },
        expand_from
    );
    let mut done: Vec<Option<Stats>> = vec![None; nblocks];
    let mut log: Option<File> = None;
    let mut cliques_log: Option<File> = None;
    if let Some(path) = &checkpoint {
        if let Ok(f) = File::open(path) {
            let mut lines = BufReader::new(f).lines();
            let first = lines.next().map(|l| l.unwrap()).unwrap_or_default();
            assert!(first == header, "checkpoint header mismatch:\n  file: {}\n  now:  {}", first, header);
            for l in lines {
                let l = l.unwrap();
                if let Some((b, s, _)) = parse_block_line(&l) {
                    assert!(b < nblocks);
                    done[b] = Some(s);
                }
            }
            log = Some(OpenOptions::new().append(true).open(path).unwrap());
        } else {
            let mut f = File::create(path).unwrap();
            writeln!(f, "{}", header).unwrap();
            log = Some(f);
        }
        cliques_log = Some(OpenOptions::new().create(true).append(true).open(format!("{}.cliques", path)).unwrap());
    }
    let resumed = done.iter().filter(|d| d.is_some()).count();
    if resumed > 0 {
        println!("resuming: {} of {} blocks already in the checkpoint", resumed, nblocks);
    }

    let next = AtomicUsize::new(0);
    let finished = AtomicUsize::new(resumed);
    let out = Mutex::new((done, log, cliques_log, Vec::<Vec<u32>>::new(), Instant::now()));
    let t_run = Instant::now();
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut search = Search::new(&ctx);
                loop {
                    if t_run.elapsed().as_secs_f64() > time_limit {
                        break;
                    }
                    let b = next.fetch_add(1, Ordering::Relaxed);
                    if b >= nblocks {
                        break;
                    }
                    if b % sample != 0 || out.lock().unwrap().0[b].is_some() {
                        continue;
                    }
                    let tb = Instant::now();
                    search.st = Stats::new();
                    search.saved.clear();
                    for ri in b * block..((b + 1) * block).min(nroots) {
                        search.process_root(ri);
                    }
                    let secs = tb.elapsed().as_secs_f64();
                    let mut g = out.lock().unwrap();
                    if let Some(f) = g.2.as_mut() {
                        let mut text = String::new();
                        for k in &search.saved {
                            text.push_str(&clique_line(k));
                            text.push('\n');
                        }
                        f.write_all(text.as_bytes()).unwrap();
                        f.flush().unwrap();
                    }
                    if let Some(f) = g.1.as_mut() {
                        writeln!(f, "{}", block_line(b, &search.st, secs)).unwrap();
                        f.flush().unwrap();
                    }
                    g.0[b] = Some(search.st.clone());
                    g.3.append(&mut search.saved);
                    let fin = finished.fetch_add(1, Ordering::Relaxed) + 1;
                    if g.4.elapsed().as_secs_f64() > 60.0 {
                        g.4 = Instant::now();
                        eprintln!("[{:8.0}s] {} of {} blocks done", t_run.elapsed().as_secs_f64(), fin, nblocks);
                    }
                }
            });
        }
    });
    let (done, _, _, saved, _) = out.into_inner().unwrap();

    let mut total = Stats::new();
    let ndone = done.iter().filter(|d| d.is_some()).count();
    for s in done.iter().flatten() {
        total.add(s);
    }
    let run_secs = t_run.elapsed().as_secs_f64();
    println!("search time this run: {:.1}s   dot-product tests so far: {}", run_secs, total.pairs);
    println!("blocks done: {} of {}   roots processed: {} of {}", ndone, nblocks, total.roots, nroots);
    println!("largest candidate set: {}   largest second-level set: {}", total.max_m, total.max_d);
    let label = if d4 { "cliques found (d4-anchored)" } else { "cliques (all)" };
    println!("size  columns  {:>28}{}", label, if d4 { "   all cliques (orbit-weighted)" } else { "" });
    for k in 1..=MAXK {
        if total.cnt[k] == 0 {
            continue;
        }
        let mut line = format!("{:4}  {:7}  {:>28}", k, k + 1, total.cnt[k]);
        if d4 && k >= expand_from {
            assert!(total.wsum[k] % WDEN == 0 || ndone < nblocks, "orbit weights do not sum to an integer");
            line.push_str(&format!("   {}", total.wsum[k] / WDEN));
        }
        println!("{}", line);
    }
    let maxk = (1..=MAXK).rev().find(|&k| total.cnt[k] > 0).unwrap_or(0);
    if ndone == nblocks {
        println!("COMPLETE: every root was searched.  Largest clique: {}  =>  maximum number of columns for n = {}: {}", maxk, n, maxk + 1);
    } else {
        println!("INCOMPLETE: {} of {} blocks searched (largest clique so far: {}); no conclusion about non-existence.", ndone, nblocks, maxk);
    }
    if let Some(path) = design_out {
        if let Some(best) = saved.iter().max_by_key(|k| k.len()) {
            let mut f = File::create(&path).unwrap();
            for r in 0..n {
                let mut row = format!("{}", ctx.lev[r]);
                for &x in best {
                    row.push_str(&format!(" {}", ctx.e[x as usize][r]));
                }
                writeln!(f, "{}", row).unwrap();
            }
            println!("wrote a design with {} columns to {}", best.len() + 1, path);
        }
    }
}
