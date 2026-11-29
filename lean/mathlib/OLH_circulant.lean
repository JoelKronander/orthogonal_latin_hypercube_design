import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring
import OLH

/-!
# Circulant blocks: sums over a cyclic index, and Proposition 2

Sequences of length `q` are functions `ℕ → ℤ` read at the indices `0, …, q - 1`.

* `pcc q x y s` is the periodic cross-correlation `Σ_t x_t y_(t+s)`, indices modulo `q`;
  `pcc q x x s` is the periodic autocorrelation `P_x(s)` of the paper.
* `conv q x y w` is the cyclic convolution `Σ_t x_t y_(w-t)`.
* `sum_rr`, `sum_ss`, `sum_rs`, `sum_sr`: a sum `Σ_i x(φ i) y(ψ i)` in which `φ` and `ψ` are
  each a reflection `i ↦ c - i` or a shift `i ↦ i + e` modulo `q` is a correlation or a
  convolution.  These are the sums that the entries of circulant blocks produce.

**Proposition 2** (`prop2`): the design `tcb q f a b V W` of Section 4.2 of the paper, two
circulant blocks with a border,

```
       A        B
X =   -Bᵀ       Aᵀ
      V·1ᵀ     W·1ᵀ
```

is an OLH(2q + f, 2q) if (i) the entries of `a`, of `-b` and of `V` together are the levels,
and so are the entries of `a`, of `b` and of `W`; (ii) `P_a(s) + P_b(s) = -V·V` for
`s = 1, …, ⌊q/2⌋`; (iii) `V·W = 0`.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHCirc

open OLH

/-! ## Indices modulo `q` -/

theorem mod_cases {x q : ℕ} (hx : x < 2 * q) :
    (x < q ∧ x % q = x) ∨ (q ≤ x ∧ x % q = x - q) := by
  by_cases h : x < q
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A list of `q` different numbers below `q` is a rearrangement of `0, …, q - 1`. -/
theorem perm_range_of_inj (q : ℕ) (σ : ℕ → ℕ) (hlt : ∀ i, i < q → σ i < q)
    (hinj : ∀ i, i < q → ∀ j, j < q → σ i = σ j → i = j) :
    ((List.range q).map σ).Perm (List.range q) := by
  apply List.Subperm.perm_of_length_le
  · apply List.Nodup.subperm
    · exact List.Nodup.map_on
        (fun x hx y hy h => hinj x (List.mem_range.mp hx) y (List.mem_range.mp hy) h)
        List.nodup_range
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hlt i (List.mem_range.mp hi))
  · simp

/-- The reflection `i ↦ c - i` modulo `q`. -/
theorem refl_perm (q c : ℕ) (hc : c < q) :
    ((List.range q).map (fun i => (c + q - i) % q)).Perm (List.range q) := by
  apply perm_range_of_inj
  · intro i _
    exact Nat.mod_lt _ (by omega)
  · intro i hi j hj h
    rcases mod_cases (x := c + q - i) (q := q) (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases mod_cases (x := c + q - j) (q := q) (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
      omega

/-- The shift `i ↦ i + e` modulo `q`. -/
theorem shift_perm (q e : ℕ) (he : e ≤ q) :
    ((List.range q).map (fun i => (i + e) % q)).Perm (List.range q) := by
  apply perm_range_of_inj
  · intro i hi
    exact Nat.mod_lt _ (by omega)
  · intro i hi j hj h
    rcases mod_cases (x := i + e) (q := q) (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases mod_cases (x := j + e) (q := q) (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
      omega

/-- A sequence read along a rearrangement of the indices is a rearrangement of the sequence. -/
theorem perm_map_of {q : ℕ} {σ : ℕ → ℕ} (hσ : ((List.range q).map σ).Perm (List.range q))
    (x : ℕ → ℤ) : ((List.range q).map (fun i => x (σ i))).Perm ((List.range q).map x) := by
  have h := hσ.map x
  rw [List.map_map] at h
  exact h

/-- A sum over `0, …, q - 1` does not change when the index runs through a rearrangement. -/
theorem sum_reindex {q : ℕ} {σ : ℕ → ℕ} (hσ : ((List.range q).map σ).Perm (List.range q))
    (g : ℕ → ℤ) :
    ((List.range q).map (fun r => g (σ r))).sum = ((List.range q).map g).sum :=
  (perm_map_of hσ g).sum_eq

theorem sum_map_neg (L : List ℕ) (g : ℕ → ℤ) :
    (L.map (fun t => -g t)).sum = -(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      ring

/-! ## Correlations and convolutions -/

/-- The periodic cross-correlation `Σ_t x_t y_(t+s)`. -/
def pcc (q : ℕ) (x y : ℕ → ℤ) (s : ℕ) : ℤ :=
  ((List.range q).map (fun t => x t * y ((t + s) % q))).sum

/-- The cyclic convolution `Σ_t x_t y_(w-t)`. -/
def conv (q : ℕ) (x y : ℕ → ℤ) (w : ℕ) : ℤ :=
  ((List.range q).map (fun t => x t * y ((w + q - t) % q))).sum

/-- Two reflections. -/
theorem sum_rr (q : ℕ) (x y : ℕ → ℤ) {c c' : ℕ} (hc : c < q) (_hc' : c' < q) :
    ((List.range q).map (fun i => x ((c + q - i) % q) * y ((c' + q - i) % q))).sum =
      pcc q x y ((c' + q - c) % q) := by
  unfold pcc
  rw [← sum_reindex (refl_perm q c hc) (fun t => x t * y ((t + (c' + q - c) % q) % q))]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have e : ((c + q - i) % q + (c' + q - c) % q) % q = (c' + q - i) % q := by
    rw [← Nat.add_mod]
    have e1 : c + q - i + (c' + q - c) = (c' + q - i) + q := by omega
    rw [e1, Nat.add_mod_right]
  show x _ * y _ = x _ * y _
  rw [e]

/-- Two shifts. -/
theorem sum_ss (q : ℕ) (x y : ℕ → ℤ) {e e' : ℕ} (he : e ≤ q) (_he' : e' ≤ q) :
    ((List.range q).map (fun i => x ((i + e) % q) * y ((i + e') % q))).sum =
      pcc q x y ((e' + q - e) % q) := by
  unfold pcc
  rw [← sum_reindex (shift_perm q e he) (fun t => x t * y ((t + (e' + q - e) % q) % q))]
  congr 1
  apply List.map_congr_left
  intro i _
  have h0 : ((i + e) % q + (e' + q - e) % q) % q = (i + e') % q := by
    rw [← Nat.add_mod]
    have e1 : i + e + (e' + q - e) = (i + e') + q := by omega
    rw [e1, Nat.add_mod_right]
  show x _ * y _ = x _ * y _
  rw [h0]

/-- A reflection and a shift. -/
theorem sum_rs (q : ℕ) (x y : ℕ → ℤ) {c e : ℕ} (hc : c < q) (he : e ≤ q) :
    ((List.range q).map (fun i => x ((c + q - i) % q) * y ((i + e) % q))).sum =
      conv q x y ((c + e) % q) := by
  unfold conv
  rw [← sum_reindex (refl_perm q c hc) (fun t => x t * y (((c + e) % q + q - t) % q))]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hq : 0 < q := by omega
  have h0 : ((c + e) % q + q - (c + q - i) % q) % q = (i + e) % q := by
    have b1 : (c + e) % q < q := Nat.mod_lt _ hq
    have b2 : (c + q - i) % q < q := Nat.mod_lt _ hq
    rcases mod_cases (x := c + e) (q := q) (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases mod_cases (x := c + q - i) (q := q) (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
      rcases mod_cases (x := i + e) (q := q) (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩ <;>
      rcases mod_cases (x := (c + e) % q + q - (c + q - i) % q) (q := q) (by omega)
        with ⟨_, e4⟩ | ⟨_, e4⟩ <;>
      omega
  show x _ * y _ = x _ * y _
  rw [h0]

/-- A shift and a reflection. -/
theorem sum_sr (q : ℕ) (x y : ℕ → ℤ) {c e : ℕ} (hc : c < q) (he : e ≤ q) :
    ((List.range q).map (fun i => x ((i + e) % q) * y ((c + q - i) % q))).sum =
      conv q x y ((c + e) % q) := by
  unfold conv
  rw [← sum_reindex (shift_perm q e he) (fun t => x t * y (((c + e) % q + q - t) % q))]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hq : 0 < q := by omega
  have h0 : ((c + e) % q + q - (i + e) % q) % q = (c + q - i) % q := by
    have b1 : (c + e) % q < q := Nat.mod_lt _ hq
    have b2 : (i + e) % q < q := Nat.mod_lt _ hq
    rcases mod_cases (x := c + e) (q := q) (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases mod_cases (x := c + q - i) (q := q) (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
      rcases mod_cases (x := i + e) (q := q) (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩ <;>
      rcases mod_cases (x := (c + e) % q + q - (i + e) % q) (q := q) (by omega)
        with ⟨_, e4⟩ | ⟨_, e4⟩ <;>
      omega
  show x _ * y _ = x _ * y _
  rw [h0]

/-- `Σ_t x_t y_(t+u) = Σ_t y_t x_(t-u)`. -/
theorem pcc_swap (q : ℕ) (x y : ℕ → ℤ) {c c' : ℕ} (hc : c < q) (hc' : c' < q) :
    pcc q x y ((c' + q - c) % q) = pcc q y x ((c + q - c') % q) := by
  rw [← sum_rr q x y hc hc', ← sum_rr q y x hc' hc]
  congr 1
  apply List.map_congr_left
  intro i _
  exact mul_comm _ _

/-- The periodic autocorrelation is symmetric: `P_x(s) = P_x(q - s)`. -/
theorem pac_symm (q : ℕ) (x : ℕ → ℤ) {s : ℕ} (hs1 : 1 ≤ s) (hs : s < q) :
    pcc q x x s = pcc q x x (q - s) := by
  have h := pcc_swap q x x (c := 0) (c' := s) (by omega) hs
  have e1 : (s + q - 0) % q = s := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  have e2 : (0 + q - s) % q = q - s := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2] at h
  exact h

/-- The convolution is commutative. -/
theorem conv_comm (q : ℕ) (x y : ℕ → ℤ) {w : ℕ} (hw : w < q) : conv q x y w = conv q y x w := by
  unfold conv
  rw [← sum_reindex (refl_perm q w hw) (fun t => x t * y ((w + q - t) % q))]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have h0 : (w + q - (w + q - i) % q) % q = i := by
    have b2 : (w + q - i) % q < q := Nat.mod_lt _ (by omega)
    rcases mod_cases (x := w + q - i) (q := q) (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
      rcases mod_cases (x := w + q - (w + q - i) % q) (q := q) (by omega)
        with ⟨_, e4⟩ | ⟨_, e4⟩ <;>
      omega
  show x _ * y _ = y _ * x _
  rw [h0]
  exact mul_comm _ _

/-! ## Lists of two blocks of length `q` -/

theorem getD_left (q : ℕ) (f g : ℕ → ℤ) {l : ℕ} (hl : l < q) :
    ((List.range q).map f ++ (List.range q).map g).getD l 0 = f l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hl])]
  simp [hl]

theorem getD_right (q : ℕ) (f g : ℕ → ℤ) {l : ℕ} (hl : l < q) :
    ((List.range q).map f ++ (List.range q).map g).getD (q + l) 0 = g l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [hl]

theorem dot_map (L : List ℕ) (f g : ℕ → ℤ) :
    dot (L.map f) (L.map g) = (L.map (fun i => f i * g i)).sum := by
  induction L with
  | nil => simp [dot]
  | cons a L ih => simp [dot, ih]

theorem dot_comm : ∀ (u v : List ℤ), dot u v = dot v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: us, y :: vs => by
      simp only [dot]
      rw [dot_comm us vs, mul_comm]

/-- The inner product of two columns made of three pieces each. -/
theorem dot3 (q f : ℕ) (f1 f2 f3 g1 g2 g3 : ℕ → ℤ) :
    dot ((List.range q).map f1 ++ (List.range q).map f2 ++ (List.range f).map f3)
        ((List.range q).map g1 ++ (List.range q).map g2 ++ (List.range f).map g3) =
      ((List.range q).map (fun r => f1 r * g1 r)).sum +
      ((List.range q).map (fun r => f2 r * g2 r)).sum +
      ((List.range f).map (fun r => f3 r * g3 r)).sum := by
  rw [dot_append _ _ _ _ (by simp), dot_append _ _ _ _ (by simp), dot_map, dot_map, dot_map]

/-- The sum of the squares of the entries of a list. -/
def sq (l : List ℤ) : ℤ := (l.map (fun v => v * v)).sum

theorem sq_append (l₁ l₂ : List ℤ) : sq (l₁ ++ l₂) = sq l₁ + sq l₂ := by
  unfold sq
  rw [List.map_append, List.sum_append]

theorem sq_map (L : List ℕ) (g : ℕ → ℤ) : sq (L.map g) = (L.map (fun r => g r * g r)).sum := by
  unfold sq
  rw [List.map_map]
  rfl

theorem sq_perm {l₁ l₂ : List ℤ} (h : l₁.Perm l₂) : sq l₁ = sq l₂ :=
  (h.map _).sum_eq

/-! ## Proposition 2 -/

/-- Row `i` of the block `(A, B)`. -/
def rowTop (q : ℕ) (a b : ℕ → ℤ) (i : ℕ) : List ℤ :=
  (List.range q).map (fun j => a ((j + q - i) % q)) ++
    (List.range q).map (fun j => b ((j + q - i) % q))

/-- Row `i` of the block `(-Bᵀ, Aᵀ)`. -/
def rowMid (q : ℕ) (a b : ℕ → ℤ) (i : ℕ) : List ℤ :=
  (List.range q).map (fun j => -b ((i + (q - j)) % q)) ++
    (List.range q).map (fun j => a ((i + (q - j)) % q))

/-- Border row `r`. -/
def rowBorder (q : ℕ) (V W : ℕ → ℤ) (r : ℕ) : List ℤ :=
  (List.range q).map (fun _ => V r) ++ (List.range q).map (fun _ => W r)

/-- The design `X` of Section 4.2: two circulant blocks with first rows `a` and `b`, and a
border of `f` rows with the entries `V` and `W`. -/
def tcb (q f : ℕ) (a b V W : ℕ → ℤ) : List (List ℤ) :=
  (List.range q).map (rowTop q a b) ++ (List.range q).map (rowMid q a b) ++
    (List.range f).map (rowBorder q V W)

theorem col_tcb_left (q f : ℕ) (a b V W : ℕ → ℤ) {l : ℕ} (hl : l < q) :
    col (tcb q f a b V W) l =
      (List.range q).map (fun i => a ((l + q - i) % q)) ++
      (List.range q).map (fun i => -b ((i + (q - l)) % q)) ++ (List.range f).map V := by
  unfold tcb
  rw [col_append, col_append]
  unfold col
  rw [List.map_map, List.map_map, List.map_map]
  congr 1
  · congr 1
    · apply List.map_congr_left
      intro i _
      exact getD_left q _ _ hl
    · apply List.map_congr_left
      intro i _
      exact getD_left q _ _ hl
  · apply List.map_congr_left
    intro r _
    exact getD_left q _ _ hl

theorem col_tcb_right (q f : ℕ) (a b V W : ℕ → ℤ) {l : ℕ} (hl : l < q) :
    col (tcb q f a b V W) (q + l) =
      (List.range q).map (fun i => b ((l + q - i) % q)) ++
      (List.range q).map (fun i => a ((i + (q - l)) % q)) ++ (List.range f).map W := by
  unfold tcb
  rw [col_append, col_append]
  unfold col
  rw [List.map_map, List.map_map, List.map_map]
  congr 1
  · congr 1
    · apply List.map_congr_left
      intro i _
      exact getD_right q _ _ hl
    · apply List.map_congr_left
      intro i _
      exact getD_right q _ _ hl
  · apply List.map_congr_left
    intro r _
    exact getD_right q _ _ hl

/-- **Proposition 2.** -/
theorem prop2 (q f : ℕ) (a b V W : ℕ → ℤ)
    (h1 : ((List.range q).map a ++ (List.range q).map (fun t => -b t) ++
      (List.range f).map V).Perm (levels (q + q + f)))
    (h1' : ((List.range q).map a ++ (List.range q).map b ++
      (List.range f).map W).Perm (levels (q + q + f)))
    (h2 : ∀ s, 1 ≤ s → s ≤ q / 2 →
      pcc q a a s + pcc q b b s = -((List.range f).map (fun r => V r * V r)).sum)
    (h3 : ((List.range f).map (fun r => V r * W r)).sum = 0) :
    IsOLH (q + q + f) (q + q) (tcb q f a b V W) := by
  -- (ii) for every `s` from 1 to `q - 1`
  have h2all : ∀ s, 1 ≤ s → s < q →
      pcc q a a s + pcc q b b s = -((List.range f).map (fun r => V r * V r)).sum := by
    intro s hs1 hs
    by_cases hh : s ≤ q / 2
    · exact h2 s hs1 hh
    · rw [pac_symm q a hs1 hs, pac_symm q b hs1 hs]
      exact h2 (q - s) (by omega) (by omega)
  -- `V·V = W·W`
  have hVW : ((List.range f).map (fun r => V r * V r)).sum =
      ((List.range f).map (fun r => W r * W r)).sum := by
    have e1 := sq_perm h1
    have e2 := sq_perm h1'
    rw [sq_append, sq_append, sq_map, sq_map, sq_map] at e1 e2
    have e3 : ((List.range q).map (fun r => -b r * -b r)).sum =
        ((List.range q).map (fun r => b r * b r)).sum := by
      congr 1
      apply List.map_congr_left
      intro t _
      exact neg_mul_neg _ _
    rw [e3] at e1
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the number of rows
    simp [tcb]
    omega
  · -- the length of each row
    intro r hr
    simp only [tcb, List.mem_append, List.mem_map, List.mem_range] at hr
    rcases hr with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩ <;>
      simp [rowTop, rowMid, rowBorder]
  · -- every column is a rearrangement of the levels
    intro j hj
    by_cases hjq : j < q
    · rw [col_tcb_left q f a b V W hjq]
      refine List.Perm.trans ?_ h1
      exact ((perm_map_of (refl_perm q j hjq) a).append
        (perm_map_of (shift_perm q (q - j) (by omega)) (fun t => -b t))).append_right _
    · obtain ⟨l, rfl⟩ : ∃ l, j = q + l := ⟨j - q, by omega⟩
      have hl : l < q := by omega
      rw [col_tcb_right q f a b V W hl]
      refine List.Perm.trans ?_ h1'
      refine List.Perm.append_right _ ?_
      exact ((perm_map_of (refl_perm q l hl) b).append
        (perm_map_of (shift_perm q (q - l) (by omega)) a)).trans List.perm_append_comm
  · -- two different columns are orthogonal
    -- a column of the left half and a column of the right half
    have cross : ∀ l l', l < q → l' < q →
        dot (col (tcb q f a b V W) l) (col (tcb q f a b V W) (q + l')) = 0 := by
      intro l l' hl hl'
      rw [col_tcb_left q f a b V W hl, col_tcb_right q f a b V W hl', dot3,
        sum_rr q a b hl hl', h3]
      have e1 : ((List.range q).map (fun r => -b ((r + (q - l)) % q) * a ((r + (q - l')) % q))).sum
          = -((List.range q).map (fun r => a ((r + (q - l')) % q) * b ((r + (q - l)) % q))).sum := by
        rw [← sum_map_neg]
        congr 1
        apply List.map_congr_left
        intro r _
        ring
      rw [e1, sum_ss q a b (by omega) (by omega)]
      have e2 : (q - l + q - (q - l')) % q = (l' + q - l) % q := by
        congr 1
        omega
      rw [e2]
      omega
    intro i hi j hj hij
    by_cases hiq : i < q
    · by_cases hjq : j < q
      · -- both in the left half
        rw [col_tcb_left q f a b V W hiq, col_tcb_left q f a b V W hjq, dot3, sum_rr q a a hiq hjq]
        have e1 : ((List.range q).map
            (fun r => -b ((r + (q - i)) % q) * -b ((r + (q - j)) % q))).sum
            = ((List.range q).map (fun r => b ((r + (q - j)) % q) * b ((r + (q - i)) % q))).sum := by
          congr 1
          apply List.map_congr_left
          intro r _
          ring
        rw [e1, sum_ss q b b (by omega) (by omega)]
        have e2 : (q - i + q - (q - j)) % q = (j + q - i) % q := by
          congr 1
          omega
        rw [e2]
        have hs := h2all ((j + q - i) % q)
        rcases mod_cases (x := j + q - i) (q := q) (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩
        · have := hs (by omega) (by omega)
          omega
        · have := hs (by omega) (by omega)
          omega
      · obtain ⟨l, rfl⟩ : ∃ l, j = q + l := ⟨j - q, by omega⟩
        exact cross i l hiq (by omega)
    · obtain ⟨l, rfl⟩ : ∃ l, i = q + l := ⟨i - q, by omega⟩
      have hl : l < q := by omega
      by_cases hjq : j < q
      · rw [dot_comm]
        exact cross j l hjq hl
      · -- both in the right half
        obtain ⟨l', rfl⟩ : ∃ l', j = q + l' := ⟨j - q, by omega⟩
        have hl' : l' < q := by omega
        rw [col_tcb_right q f a b V W hl, col_tcb_right q f a b V W hl', dot3,
          sum_rr q b b hl hl', sum_ss q a a (by omega) (by omega)]
        have e2 : (q - l' + q - (q - l)) % q = (l + q - l') % q := by
          congr 1
          omega
        rw [e2, pcc_swap q a a hl' hl, ← hVW]
        have hs := h2all ((l' + q - l) % q)
        rcases mod_cases (x := l' + q - l) (q := q) (by omega) with ⟨_, e3⟩ | ⟨_, e3⟩
        · have := hs (by omega) (by omega)
          omega
        · have := hs (by omega) (by omega)
          omega

end OLHCirc
