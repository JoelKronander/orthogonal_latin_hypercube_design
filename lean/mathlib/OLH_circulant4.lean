import Mathlib.Tactic.Linarith
import OLH_circulant

/-!
# Proposition 5: four circulant blocks in the Goethals–Seidel array, with a border

`a, b, c, d` are sequences of length `q`, `A, B, C, D` the circulant matrices with these
first rows, and `R` the matrix with ones on the back diagonal.  The Goethals–Seidel array is

```
         A     BR     CR     DR
G  =    -BR    A      DᵀR   -CᵀR
        -CR   -DᵀR    A      BᵀR
        -DR    CᵀR   -BᵀR    A
```

The design `gs q f z a b c d k0 k1 k2 k3` of Section 4.5 of the paper consists of `G`, of `f`
border rows in which `k_j r` stands under each column of block `j`, and of `z` rows of zeros
(`z = 0` or `1`).

**Proposition 5** (`prop5`): this design is an OLH(4q + f + z, 4q) if (i) for each block `j`
the entries of `a, b, c, d` with the signs `(a, -b, -c, -d)`, `(a, b, c, -d)`, `(a, -b, c, d)`,
`(a, b, -c, d)`, the entries of `k_j` and the `z` zeros are together the levels; (ii) the
`k_j` are mutually orthogonal and have the same squared length `ρ`;
(iii) `P_a(s) + P_b(s) + P_c(s) + P_d(s) = -ρ` for `s = 1, …, ⌊q/2⌋`.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

set_option linter.unusedSimpArgs false

namespace OLHCirc

open OLH

/-! ## Signs -/

theorem pcc_neg_left (q : ℕ) (x y : ℕ → ℤ) (s : ℕ) :
    pcc q (fun t => -x t) y s = -pcc q x y s := by
  unfold pcc
  rw [← sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro t _
  ring

theorem pcc_neg_right (q : ℕ) (x y : ℕ → ℤ) (s : ℕ) :
    pcc q x (fun t => -y t) s = -pcc q x y s := by
  unfold pcc
  rw [← sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro t _
  show x t * -y _ = -(x t * y _)
  ring

theorem conv_neg_left (q : ℕ) (x y : ℕ → ℤ) (w : ℕ) :
    conv q (fun t => -x t) y w = -conv q x y w := by
  unfold conv
  rw [← sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro t _
  ring

theorem conv_neg_right (q : ℕ) (x y : ℕ → ℤ) (w : ℕ) :
    conv q x (fun t => -y t) w = -conv q x y w := by
  unfold conv
  rw [← sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro t _
  show x t * -y _ = -(x t * y _)
  ring

/-! ## The sums of the entries of two blocks

A block of `G` read down a column at offset `l` is a sequence read at one of three kinds of
indices: `(l + q - i) % q` for `A`, `(q - 1 - l + q - i) % q` for `BR, CR, DR`, and
`(i + (l + 1)) % q` for `BᵀR, CᵀR, DᵀR`. -/

section sums

variable (q : ℕ) (x y : ℕ → ℤ) {l l' : ℕ}

theorem sum_AA (hl : l < q) (hl' : l' < q) :
    ((List.range q).map (fun i => x ((l + q - i) % q) * y ((l' + q - i) % q))).sum =
      pcc q x y ((l' + q - l) % q) :=
  sum_rr q x y hl hl'

theorem sum_RR (hl : l < q) (hl' : l' < q) :
    ((List.range q).map
      (fun i => x ((q - 1 - l + q - i) % q) * y ((q - 1 - l' + q - i) % q))).sum =
      pcc q x y ((l + q - l') % q) := by
  rw [sum_rr q x y (c := q - 1 - l) (c' := q - 1 - l') (by omega) (by omega)]
  have e : q - 1 - l' + q - (q - 1 - l) = l + q - l' := by omega
  rw [e]

theorem sum_AR (hl : l < q) (hl' : l' < q) :
    ((List.range q).map
      (fun i => x ((l + q - i) % q) * y ((q - 1 - l' + q - i) % q))).sum =
      pcc q x y ((q - 1 - l' + q - l) % q) :=
  sum_rr q x y (c := l) (c' := q - 1 - l') hl (by omega)

theorem sum_RA (hl : l < q) (hl' : l' < q) :
    ((List.range q).map
      (fun i => x ((q - 1 - l + q - i) % q) * y ((l' + q - i) % q))).sum =
      pcc q y x ((q - 1 - l' + q - l) % q) := by
  have h := sum_rr q y x (c := l') (c' := q - 1 - l) hl' (by omega)
  have e : q - 1 - l + q - l' = q - 1 - l' + q - l := by omega
  rw [e] at h
  rw [← h]
  congr 1
  apply List.map_congr_left
  intro i _
  exact mul_comm _ _

theorem sum_SS (hl : l < q) (hl' : l' < q) :
    ((List.range q).map (fun i => x ((i + (l + 1)) % q) * y ((i + (l' + 1)) % q))).sum =
      pcc q x y ((l' + q - l) % q) := by
  rw [sum_ss q x y (e := l + 1) (e' := l' + 1) (by omega) (by omega)]
  have e : l' + 1 + q - (l + 1) = l' + q - l := by omega
  rw [e]

theorem sum_RS (hl : l < q) (hl' : l' < q) :
    ((List.range q).map
      (fun i => x ((q - 1 - l + q - i) % q) * y ((i + (l' + 1)) % q))).sum =
      conv q x y ((l' + q - l) % q) := by
  rw [sum_rs q x y (c := q - 1 - l) (e := l' + 1) (by omega) (by omega)]
  have e : q - 1 - l + (l' + 1) = l' + q - l := by omega
  rw [e]

theorem sum_AS (hl : l < q) (hl' : l' < q) :
    ((List.range q).map (fun i => x ((l + q - i) % q) * y ((i + (l' + 1)) % q))).sum =
      conv q x y ((l + l' + 1) % q) := by
  rw [sum_rs q x y (c := l) (e := l' + 1) hl (by omega)]
  have e : l + (l' + 1) = l + l' + 1 := by omega
  rw [e]

theorem sum_SA (hl : l < q) (hl' : l' < q) :
    ((List.range q).map (fun i => x ((i + (l + 1)) % q) * y ((l' + q - i) % q))).sum =
      conv q y x ((l + l' + 1) % q) := by
  rw [sum_sr q x y (c := l') (e := l + 1) hl' (by omega),
    conv_comm q x y (Nat.mod_lt _ (by omega))]
  have e : l' + (l + 1) = l + l' + 1 := by omega
  rw [e]

/-- `Σ_t x_t y_(t + l - l') = Σ_t y_t x_(t + l' - l)`. -/
theorem pcc_flip (hl : l < q) (hl' : l' < q) :
    pcc q x y ((l + q - l') % q) = pcc q y x ((l' + q - l) % q) :=
  pcc_swap q x y hl' hl

end sums

/-! ## Lists of four blocks of length `q` -/

theorem getD_append_lt (u v : List ℤ) (i : ℕ) (h : i < u.length) :
    (u ++ v).getD i 0 = u.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_append_at (u v : List ℤ) (n i : ℕ) (hn : u.length = n) :
    (u ++ v).getD (n + i) 0 = v.getD i 0 := by
  subst hn
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

theorem getD_map_range (q : ℕ) (f : ℕ → ℤ) {l : ℕ} (hl : l < q) :
    ((List.range q).map f).getD l 0 = f l := by
  simp [List.getD_eq_getElem?_getD, hl]

section four

variable (q : ℕ) (f0 f1 f2 f3 : ℕ → ℤ) {l : ℕ}

theorem getD4_0 (hl : l < q) :
    ((List.range q).map f0 ++ (List.range q).map f1 ++ (List.range q).map f2 ++
      (List.range q).map f3).getD l 0 = f0 l := by
  rw [getD_append_lt _ _ _ (by simp; omega), getD_append_lt _ _ _ (by simp; omega),
    getD_append_lt _ _ _ (by simp [hl]), getD_map_range q f0 hl]

theorem getD4_1 (hl : l < q) :
    ((List.range q).map f0 ++ (List.range q).map f1 ++ (List.range q).map f2 ++
      (List.range q).map f3).getD (q + l) 0 = f1 l := by
  rw [getD_append_lt _ _ _ (by simp; omega), getD_append_lt _ _ _ (by simp; omega),
    getD_append_at _ _ q l (by simp), getD_map_range q f1 hl]

theorem getD4_2 (hl : l < q) :
    ((List.range q).map f0 ++ (List.range q).map f1 ++ (List.range q).map f2 ++
      (List.range q).map f3).getD (q + q + l) 0 = f2 l := by
  rw [getD_append_lt _ _ _ (by simp; omega), getD_append_at _ _ (q + q) l (by simp),
    getD_map_range q f2 hl]

theorem getD4_3 (hl : l < q) :
    ((List.range q).map f0 ++ (List.range q).map f1 ++ (List.range q).map f2 ++
      (List.range q).map f3).getD (q + q + q + l) 0 = f3 l := by
  rw [getD_append_at _ _ (q + q + q) l (by simp; omega), getD_map_range q f3 hl]

end four

theorem col_map (L : List ℕ) (row : ℕ → List ℤ) (j : ℕ) :
    col (L.map row) j = L.map (fun i => (row i).getD j 0) := by
  unfold col
  rw [List.map_map]
  rfl

theorem col_six (r0 r1 r2 r3 r4 r5 : List (List ℤ)) (j : ℕ) :
    col (r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5) j =
      col r0 j ++ col r1 j ++ col r2 j ++ col r3 j ++ col r4 j ++ col r5 j := by
  simp only [col_append]

theorem append6_congr {α : Type} {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : List α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) :
    a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
  rw [h0, h1, h2, h3, h4, h5]

/-- The inner product of two columns made of six pieces each. -/
theorem dot6 (q f z : ℕ) (f0 f1 f2 f3 f4 f5 g0 g1 g2 g3 g4 g5 : ℕ → ℤ) :
    dot ((List.range q).map f0 ++ (List.range q).map f1 ++ (List.range q).map f2 ++
          (List.range q).map f3 ++ (List.range f).map f4 ++ (List.range z).map f5)
        ((List.range q).map g0 ++ (List.range q).map g1 ++ (List.range q).map g2 ++
          (List.range q).map g3 ++ (List.range f).map g4 ++ (List.range z).map g5) =
      ((List.range q).map (fun r => f0 r * g0 r)).sum +
      ((List.range q).map (fun r => f1 r * g1 r)).sum +
      ((List.range q).map (fun r => f2 r * g2 r)).sum +
      ((List.range q).map (fun r => f3 r * g3 r)).sum +
      ((List.range f).map (fun r => f4 r * g4 r)).sum +
      ((List.range z).map (fun r => f5 r * g5 r)).sum := by
  rw [dot_append _ _ _ _ (by simp), dot_append _ _ _ _ (by simp), dot_append _ _ _ _ (by simp),
    dot_append _ _ _ _ (by simp), dot_append _ _ _ _ (by simp), dot_map, dot_map, dot_map,
    dot_map, dot_map, dot_map]

/-- Four lists in another order, followed by two more lists. -/
theorem perm_1032 (p0 p1 p2 p3 t u : List ℤ) :
    (p1 ++ p0 ++ p3 ++ p2 ++ t ++ u).Perm (p0 ++ p1 ++ p2 ++ p3 ++ t ++ u) := by
  have h : (p1 ++ p0 ++ p3 ++ p2).Perm (p0 ++ p1 ++ p2 ++ p3) := by
    rw [List.append_assoc (p1 ++ p0), List.append_assoc (p0 ++ p1)]
    exact List.perm_append_comm.append List.perm_append_comm
  exact (h.append_right t).append_right u

theorem perm_2301 (p0 p1 p2 p3 t u : List ℤ) :
    (p2 ++ p3 ++ p0 ++ p1 ++ t ++ u).Perm (p0 ++ p1 ++ p2 ++ p3 ++ t ++ u) := by
  have h : (p2 ++ p3 ++ p0 ++ p1).Perm (p0 ++ p1 ++ p2 ++ p3) := by
    rw [List.append_assoc (p2 ++ p3), List.append_assoc (p0 ++ p1)]
    exact List.perm_append_comm
  exact (h.append_right t).append_right u

theorem perm_3210 (p0 p1 p2 p3 t u : List ℤ) :
    (p3 ++ p2 ++ p1 ++ p0 ++ t ++ u).Perm (p0 ++ p1 ++ p2 ++ p3 ++ t ++ u) := by
  have h : (p3 ++ p2 ++ p1 ++ p0).Perm (p0 ++ p1 ++ p2 ++ p3) := by
    rw [List.append_assoc (p3 ++ p2), List.append_assoc (p0 ++ p1)]
    exact List.perm_append_comm.trans (List.perm_append_comm.append List.perm_append_comm)
  exact (h.append_right t).append_right u

/-! ## The design -/

section design

variable (q f z : ℕ) (a b c d k0 k1 k2 k3 : ℕ → ℤ)

/-- Row `i` of `(A, BR, CR, DR)`. -/
def gRow0 (i : ℕ) : List ℤ :=
  (List.range q).map (fun l => a ((l + q - i) % q)) ++
  (List.range q).map (fun l => b ((q - 1 - l + q - i) % q)) ++
  (List.range q).map (fun l => c ((q - 1 - l + q - i) % q)) ++
  (List.range q).map (fun l => d ((q - 1 - l + q - i) % q))

/-- Row `i` of `(-BR, A, DᵀR, -CᵀR)`. -/
def gRow1 (i : ℕ) : List ℤ :=
  (List.range q).map (fun l => -b ((q - 1 - l + q - i) % q)) ++
  (List.range q).map (fun l => a ((l + q - i) % q)) ++
  (List.range q).map (fun l => d ((i + (l + 1)) % q)) ++
  (List.range q).map (fun l => -c ((i + (l + 1)) % q))

/-- Row `i` of `(-CR, -DᵀR, A, BᵀR)`. -/
def gRow2 (i : ℕ) : List ℤ :=
  (List.range q).map (fun l => -c ((q - 1 - l + q - i) % q)) ++
  (List.range q).map (fun l => -d ((i + (l + 1)) % q)) ++
  (List.range q).map (fun l => a ((l + q - i) % q)) ++
  (List.range q).map (fun l => b ((i + (l + 1)) % q))

/-- Row `i` of `(-DR, CᵀR, -BᵀR, A)`. -/
def gRow3 (i : ℕ) : List ℤ :=
  (List.range q).map (fun l => -d ((q - 1 - l + q - i) % q)) ++
  (List.range q).map (fun l => c ((i + (l + 1)) % q)) ++
  (List.range q).map (fun l => -b ((i + (l + 1)) % q)) ++
  (List.range q).map (fun l => a ((l + q - i) % q))

/-- Border row `r`: `k_j r` under each column of block `j`. -/
def kRow (r : ℕ) : List ℤ :=
  (List.range q).map (fun _ => k0 r) ++ (List.range q).map (fun _ => k1 r) ++
  (List.range q).map (fun _ => k2 r) ++ (List.range q).map (fun _ => k3 r)

/-- A row of zeros. -/
def zRow (_ : ℕ) : List ℤ :=
  (List.range q).map (fun _ => (0 : ℤ)) ++ (List.range q).map (fun _ => (0 : ℤ)) ++
  (List.range q).map (fun _ => (0 : ℤ)) ++ (List.range q).map (fun _ => (0 : ℤ))

/-- The design `X` of Section 4.5: the Goethals–Seidel array of four circulant blocks, `f`
border rows and `z` rows of zeros. -/
def gs : List (List ℤ) :=
  (List.range q).map (gRow0 q a b c d) ++ (List.range q).map (gRow1 q a b c d) ++
  (List.range q).map (gRow2 q a b c d) ++ (List.range q).map (gRow3 q a b c d) ++
  (List.range f).map (kRow q k0 k1 k2 k3) ++ (List.range z).map (zRow q)

variable {l : ℕ}

theorem col_gs0 (hl : l < q) :
    col (gs q f z a b c d k0 k1 k2 k3) l =
      (List.range q).map (fun i => a ((l + q - i) % q)) ++
      (List.range q).map (fun i => -b ((q - 1 - l + q - i) % q)) ++
      (List.range q).map (fun i => -c ((q - 1 - l + q - i) % q)) ++
      (List.range q).map (fun i => -d ((q - 1 - l + q - i) % q)) ++
      (List.range f).map k0 ++ (List.range z).map (fun _ => (0 : ℤ)) := by
  unfold gs
  rw [col_six, col_map, col_map, col_map, col_map, col_map, col_map]
  apply append6_congr <;> (apply List.map_congr_left; intro i _)
  · exact getD4_0 q _ _ _ _ hl
  · exact getD4_0 q _ _ _ _ hl
  · exact getD4_0 q _ _ _ _ hl
  · exact getD4_0 q _ _ _ _ hl
  · exact getD4_0 q _ _ _ _ hl
  · exact getD4_0 q _ _ _ _ hl

theorem col_gs1 (hl : l < q) :
    col (gs q f z a b c d k0 k1 k2 k3) (q + l) =
      (List.range q).map (fun i => b ((q - 1 - l + q - i) % q)) ++
      (List.range q).map (fun i => a ((l + q - i) % q)) ++
      (List.range q).map (fun i => -d ((i + (l + 1)) % q)) ++
      (List.range q).map (fun i => c ((i + (l + 1)) % q)) ++
      (List.range f).map k1 ++ (List.range z).map (fun _ => (0 : ℤ)) := by
  unfold gs
  rw [col_six, col_map, col_map, col_map, col_map, col_map, col_map]
  apply append6_congr <;> (apply List.map_congr_left; intro i _)
  · exact getD4_1 q _ _ _ _ hl
  · exact getD4_1 q _ _ _ _ hl
  · exact getD4_1 q _ _ _ _ hl
  · exact getD4_1 q _ _ _ _ hl
  · exact getD4_1 q _ _ _ _ hl
  · exact getD4_1 q _ _ _ _ hl

theorem col_gs2 (hl : l < q) :
    col (gs q f z a b c d k0 k1 k2 k3) (q + q + l) =
      (List.range q).map (fun i => c ((q - 1 - l + q - i) % q)) ++
      (List.range q).map (fun i => d ((i + (l + 1)) % q)) ++
      (List.range q).map (fun i => a ((l + q - i) % q)) ++
      (List.range q).map (fun i => -b ((i + (l + 1)) % q)) ++
      (List.range f).map k2 ++ (List.range z).map (fun _ => (0 : ℤ)) := by
  unfold gs
  rw [col_six, col_map, col_map, col_map, col_map, col_map, col_map]
  apply append6_congr <;> (apply List.map_congr_left; intro i _)
  · exact getD4_2 q _ _ _ _ hl
  · exact getD4_2 q _ _ _ _ hl
  · exact getD4_2 q _ _ _ _ hl
  · exact getD4_2 q _ _ _ _ hl
  · exact getD4_2 q _ _ _ _ hl
  · exact getD4_2 q _ _ _ _ hl

theorem col_gs3 (hl : l < q) :
    col (gs q f z a b c d k0 k1 k2 k3) (q + q + q + l) =
      (List.range q).map (fun i => d ((q - 1 - l + q - i) % q)) ++
      (List.range q).map (fun i => -c ((i + (l + 1)) % q)) ++
      (List.range q).map (fun i => b ((i + (l + 1)) % q)) ++
      (List.range q).map (fun i => a ((l + q - i) % q)) ++
      (List.range f).map k3 ++ (List.range z).map (fun _ => (0 : ℤ)) := by
  unfold gs
  rw [col_six, col_map, col_map, col_map, col_map, col_map, col_map]
  apply append6_congr <;> (apply List.map_congr_left; intro i _)
  · exact getD4_3 q _ _ _ _ hl
  · exact getD4_3 q _ _ _ _ hl
  · exact getD4_3 q _ _ _ _ hl
  · exact getD4_3 q _ _ _ _ hl
  · exact getD4_3 q _ _ _ _ hl
  · exact getD4_3 q _ _ _ _ hl

end design

/-! ## Proposition 5 -/

/-- **Proposition 5.** -/
theorem prop5 (q f z : ℕ) (a b c d k0 k1 k2 k3 : ℕ → ℤ) (rho : ℤ)
    (hp0 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range q).map (fun t => -c t) ++ (List.range q).map (fun t => -d t) ++
      (List.range f).map k0 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hp1 : ((List.range q).map a ++ (List.range q).map b ++
      (List.range q).map c ++ (List.range q).map (fun t => -d t) ++
      (List.range f).map k1 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hp2 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range q).map c ++ (List.range q).map d ++
      (List.range f).map k2 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hp3 : ((List.range q).map a ++ (List.range q).map b ++
      (List.range q).map (fun t => -c t) ++ (List.range q).map d ++
      (List.range f).map k3 ++ (List.range z).map (fun _ => (0 : ℤ))).Perm
        (levels (q + q + q + q + f + z)))
    (hk01 : ((List.range f).map (fun r => k0 r * k1 r)).sum = 0)
    (hk02 : ((List.range f).map (fun r => k0 r * k2 r)).sum = 0)
    (hk03 : ((List.range f).map (fun r => k0 r * k3 r)).sum = 0)
    (hk12 : ((List.range f).map (fun r => k1 r * k2 r)).sum = 0)
    (hk13 : ((List.range f).map (fun r => k1 r * k3 r)).sum = 0)
    (hk23 : ((List.range f).map (fun r => k2 r * k3 r)).sum = 0)
    (hk00 : ((List.range f).map (fun r => k0 r * k0 r)).sum = rho)
    (hk11 : ((List.range f).map (fun r => k1 r * k1 r)).sum = rho)
    (hk22 : ((List.range f).map (fun r => k2 r * k2 r)).sum = rho)
    (hk33 : ((List.range f).map (fun r => k3 r * k3 r)).sum = rho)
    (h3 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s + pcc q c c s + pcc q d d s = -rho) :
    IsOLH (q + q + q + q + f + z) (q + q + q + q) (gs q f z a b c d k0 k1 k2 k3) := by
  -- (iii) for every `s` from 1 to `q - 1`, in the form needed for two columns `l ≠ l'`
  have hsame : ∀ l l', l < q → l' < q → l ≠ l' →
      pcc q a a ((l' + q - l) % q) + pcc q b b ((l' + q - l) % q) +
        pcc q c c ((l' + q - l) % q) + pcc q d d ((l' + q - l) % q) = -rho := by
    have h3all : ∀ s, 1 ≤ s → s < q →
        pcc q a a s + pcc q b b s + pcc q c c s + pcc q d d s = -rho := by
      intro s hs1 hs
      by_cases hh : s ≤ q / 2
      · exact h3 s hs1 hh
      · rw [pac_symm q a hs1 hs, pac_symm q b hs1 hs, pac_symm q c hs1 hs, pac_symm q d hs1 hs]
        exact h3 (q - s) (by omega) (by omega)
    intro l l' hl hl' hne
    rcases mod_cases (x := l' + q - l) (q := q) (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩
    · exact h3all _ (by omega) (by omega)
    · exact h3all _ (by omega) (by omega)
  have hz : ((List.range z).map (fun _ => (0 : ℤ) * 0)).sum = 0 := by simp
  -- the three kinds of pieces are rearrangements of their sequences
  have pA : ∀ (x : ℕ → ℤ) l, l < q →
      ((List.range q).map (fun i => x ((l + q - i) % q))).Perm ((List.range q).map x) :=
    fun x l hl => perm_map_of (refl_perm q l hl) x
  have pR : ∀ (x : ℕ → ℤ) l, l < q →
      ((List.range q).map (fun i => x ((q - 1 - l + q - i) % q))).Perm ((List.range q).map x) :=
    fun x l _ => perm_map_of (refl_perm q (q - 1 - l) (by omega)) x
  have pS : ∀ (x : ℕ → ℤ) l, l < q →
      ((List.range q).map (fun i => x ((i + (l + 1)) % q))).Perm ((List.range q).map x) :=
    fun x l _ => perm_map_of (shift_perm q (l + 1) (by omega)) x
  -- two columns of the same block
  have same0 : ∀ l l', l < q → l' < q → l ≠ l' →
      dot (col (gs q f z a b c d k0 k1 k2 k3) l) (col (gs q f z a b c d k0 k1 k2 k3) l') = 0 := by
    intro l l' hl hl' hne
    rw [col_gs0 q f z a b c d k0 k1 k2 k3 hl, col_gs0 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_AA q a a hl hl', sum_RR q (fun t => -b t) (fun t => -b t) hl hl',
      sum_RR q (fun t => -c t) (fun t => -c t) hl hl',
      sum_RR q (fun t => -d t) (fun t => -d t) hl hl', hk00, hz]
    simp only [pcc_neg_left, pcc_neg_right, neg_neg]
    rw [pcc_flip q b b hl hl', pcc_flip q c c hl hl', pcc_flip q d d hl hl']
    have h0 := hsame l l' hl hl' hne
    linarith
  have same1 : ∀ l l', l < q → l' < q → l ≠ l' →
      dot (col (gs q f z a b c d k0 k1 k2 k3) (q + l))
        (col (gs q f z a b c d k0 k1 k2 k3) (q + l')) = 0 := by
    intro l l' hl hl' hne
    rw [col_gs1 q f z a b c d k0 k1 k2 k3 hl, col_gs1 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_RR q b b hl hl', sum_AA q a a hl hl',
      sum_SS q (fun t => -d t) (fun t => -d t) hl hl', sum_SS q c c hl hl', hk11, hz]
    simp only [pcc_neg_left, pcc_neg_right, neg_neg]
    rw [pcc_flip q b b hl hl']
    have h0 := hsame l l' hl hl' hne
    linarith
  have same2 : ∀ l l', l < q → l' < q → l ≠ l' →
      dot (col (gs q f z a b c d k0 k1 k2 k3) (q + q + l))
        (col (gs q f z a b c d k0 k1 k2 k3) (q + q + l')) = 0 := by
    intro l l' hl hl' hne
    rw [col_gs2 q f z a b c d k0 k1 k2 k3 hl, col_gs2 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_RR q c c hl hl', sum_SS q d d hl hl', sum_AA q a a hl hl',
      sum_SS q (fun t => -b t) (fun t => -b t) hl hl', hk22, hz]
    simp only [pcc_neg_left, pcc_neg_right, neg_neg]
    rw [pcc_flip q c c hl hl']
    have h0 := hsame l l' hl hl' hne
    linarith
  have same3 : ∀ l l', l < q → l' < q → l ≠ l' →
      dot (col (gs q f z a b c d k0 k1 k2 k3) (q + q + q + l))
        (col (gs q f z a b c d k0 k1 k2 k3) (q + q + q + l')) = 0 := by
    intro l l' hl hl' hne
    rw [col_gs3 q f z a b c d k0 k1 k2 k3 hl, col_gs3 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_RR q d d hl hl', sum_SS q (fun t => -c t) (fun t => -c t) hl hl',
      sum_SS q b b hl hl', sum_AA q a a hl hl', hk33, hz]
    simp only [pcc_neg_left, pcc_neg_right, neg_neg]
    rw [pcc_flip q d d hl hl']
    have h0 := hsame l l' hl hl' hne
    linarith
  -- two columns of different blocks
  have cross01 : ∀ l l', l < q → l' < q →
      dot (col (gs q f z a b c d k0 k1 k2 k3) l)
        (col (gs q f z a b c d k0 k1 k2 k3) (q + l')) = 0 := by
    intro l l' hl hl'
    have hW : (l' + q - l) % q < q := Nat.mod_lt _ (by omega)
    rw [col_gs0 q f z a b c d k0 k1 k2 k3 hl, col_gs1 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_AR q a b hl hl', sum_RA q (fun t => -b t) a hl hl',
      sum_RS q (fun t => -c t) (fun t => -d t) hl hl', sum_RS q (fun t => -d t) c hl hl',
      hk01, hz]
    simp only [pcc_neg_left, pcc_neg_right, conv_neg_left, conv_neg_right, neg_neg]
    rw [conv_comm q d c hW]
    ring
  have cross02 : ∀ l l', l < q → l' < q →
      dot (col (gs q f z a b c d k0 k1 k2 k3) l)
        (col (gs q f z a b c d k0 k1 k2 k3) (q + q + l')) = 0 := by
    intro l l' hl hl'
    have hW : (l' + q - l) % q < q := Nat.mod_lt _ (by omega)
    rw [col_gs0 q f z a b c d k0 k1 k2 k3 hl, col_gs2 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_AR q a c hl hl', sum_RS q (fun t => -b t) d hl hl',
      sum_RA q (fun t => -c t) a hl hl', sum_RS q (fun t => -d t) (fun t => -b t) hl hl',
      hk02, hz]
    simp only [pcc_neg_left, pcc_neg_right, conv_neg_left, conv_neg_right, neg_neg]
    rw [conv_comm q d b hW]
    ring
  have cross03 : ∀ l l', l < q → l' < q →
      dot (col (gs q f z a b c d k0 k1 k2 k3) l)
        (col (gs q f z a b c d k0 k1 k2 k3) (q + q + q + l')) = 0 := by
    intro l l' hl hl'
    have hW : (l' + q - l) % q < q := Nat.mod_lt _ (by omega)
    rw [col_gs0 q f z a b c d k0 k1 k2 k3 hl, col_gs3 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_AR q a d hl hl', sum_RS q (fun t => -b t) (fun t => -c t) hl hl',
      sum_RS q (fun t => -c t) b hl hl', sum_RA q (fun t => -d t) a hl hl', hk03, hz]
    simp only [pcc_neg_left, pcc_neg_right, conv_neg_left, conv_neg_right, neg_neg]
    rw [conv_comm q c b hW]
    ring
  have cross12 : ∀ l l', l < q → l' < q →
      dot (col (gs q f z a b c d k0 k1 k2 k3) (q + l))
        (col (gs q f z a b c d k0 k1 k2 k3) (q + q + l')) = 0 := by
    intro l l' hl hl'
    rw [col_gs1 q f z a b c d k0 k1 k2 k3 hl, col_gs2 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_RR q b c hl hl', sum_AS q a d hl hl', sum_SA q (fun t => -d t) a hl hl',
      sum_SS q c (fun t => -b t) hl hl', hk12, hz]
    simp only [pcc_neg_left, pcc_neg_right, conv_neg_left, conv_neg_right, neg_neg]
    rw [pcc_flip q b c hl hl']
    ring
  have cross13 : ∀ l l', l < q → l' < q →
      dot (col (gs q f z a b c d k0 k1 k2 k3) (q + l))
        (col (gs q f z a b c d k0 k1 k2 k3) (q + q + q + l')) = 0 := by
    intro l l' hl hl'
    rw [col_gs1 q f z a b c d k0 k1 k2 k3 hl, col_gs3 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_RR q b d hl hl', sum_AS q a (fun t => -c t) hl hl',
      sum_SS q (fun t => -d t) b hl hl', sum_SA q c a hl hl', hk13, hz]
    simp only [pcc_neg_left, pcc_neg_right, conv_neg_left, conv_neg_right, neg_neg]
    rw [pcc_flip q b d hl hl']
    ring
  have cross23 : ∀ l l', l < q → l' < q →
      dot (col (gs q f z a b c d k0 k1 k2 k3) (q + q + l))
        (col (gs q f z a b c d k0 k1 k2 k3) (q + q + q + l')) = 0 := by
    intro l l' hl hl'
    rw [col_gs2 q f z a b c d k0 k1 k2 k3 hl, col_gs3 q f z a b c d k0 k1 k2 k3 hl', dot6,
      sum_RR q c d hl hl', sum_SS q d (fun t => -c t) hl hl', sum_AS q a b hl hl',
      sum_SA q (fun t => -b t) a hl hl', hk23, hz]
    simp only [pcc_neg_left, pcc_neg_right, conv_neg_left, conv_neg_right, neg_neg]
    rw [pcc_flip q c d hl hl']
    ring
  -- every column index is an offset in one of the four blocks
  have split : ∀ i, i < q + q + q + q →
      i < q ∨ (∃ l, l < q ∧ i = q + l) ∨ (∃ l, l < q ∧ i = q + q + l) ∨
        (∃ l, l < q ∧ i = q + q + q + l) := by
    intro i hi
    by_cases h1 : i < q
    · exact Or.inl h1
    · by_cases h2 : i < q + q
      · exact Or.inr (Or.inl ⟨i - q, by omega, by omega⟩)
      · by_cases h3 : i < q + q + q
        · exact Or.inr (Or.inr (Or.inl ⟨i - (q + q), by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨i - (q + q + q), by omega, by omega⟩))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the number of rows
    simp [gs]
    omega
  · -- the length of each row
    intro r hr
    simp only [gs, List.mem_append, List.mem_map, List.mem_range] at hr
    rcases hr with ((((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) |
      ⟨i, _, rfl⟩ <;> simp [gRow0, gRow1, gRow2, gRow3, kRow, zRow] <;> omega
  · -- every column is a rearrangement of the levels
    intro j hj
    rcases split j hj with hl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · rw [col_gs0 q f z a b c d k0 k1 k2 k3 hl]
      exact ((((((pA a j hl).append (pR (fun t => -b t) j hl)).append
        (pR (fun t => -c t) j hl)).append (pR (fun t => -d t) j hl)).append_right _).append_right
        _).trans hp0
    · rw [col_gs1 q f z a b c d k0 k1 k2 k3 hl]
      exact (((((((pR b l hl).append (pA a l hl)).append (pS (fun t => -d t) l hl)).append
        (pS c l hl)).append_right _).append_right _).trans (perm_1032 _ _ _ _ _ _)).trans hp1
    · rw [col_gs2 q f z a b c d k0 k1 k2 k3 hl]
      exact (((((((pR c l hl).append (pS d l hl)).append (pA a l hl)).append
        (pS (fun t => -b t) l hl)).append_right _).append_right _).trans
        (perm_2301 _ _ _ _ _ _)).trans hp2
    · rw [col_gs3 q f z a b c d k0 k1 k2 k3 hl]
      exact (((((((pR d l hl).append (pS (fun t => -c t) l hl)).append (pS b l hl)).append
        (pA a l hl)).append_right _).append_right _).trans (perm_3210 _ _ _ _ _ _)).trans hp3
  · -- two different columns are orthogonal
    intro i hi j hj hij
    rcases split i hi with hl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;>
      rcases split j hj with hl' | ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
    · exact same0 i j hl hl' hij
    · exact cross01 i l' hl hl'
    · exact cross02 i l' hl hl'
    · exact cross03 i l' hl hl'
    · rw [dot_comm]; exact cross01 j l hl' hl
    · exact same1 l l' hl hl' (by omega)
    · exact cross12 l l' hl hl'
    · exact cross13 l l' hl hl'
    · rw [dot_comm]; exact cross02 j l hl' hl
    · rw [dot_comm]; exact cross12 l' l hl' hl
    · exact same2 l l' hl hl' (by omega)
    · exact cross23 l l' hl hl'
    · rw [dot_comm]; exact cross03 j l hl' hl
    · rw [dot_comm]; exact cross13 l' l hl' hl
    · rw [dot_comm]; exact cross23 l' l hl' hl
    · exact same3 l l' hl hl' (by omega)

end OLHCirc
