import OLH_dprod
import OLH_many

/-!
# A twisted direct product, and a lift from `m` runs to `4 m` runs

**Twisted direct product** (`tprod_isOLH`).  Let `L` be an orthogonal Latin hypercube with `n₁` runs and
`k` columns in the integer scaling.  For every row `i < n₁` and column `j < k` let `U i j` be an
arrangement of the levels of an `m`-run design, and suppose that for `j₁ ≠ j₂`

    Σ_i Σ_l  U i j₁ l * U i j₂ l = 0.

Then the design with the `n₁ m` rows `(i, l)` and the entries `U i j l + m * L i j` is an orthogonal
Latin hypercube with `n₁ m` runs and `k` columns.  The direct product `dprod_isOLH` is the case in
which `U i j` does not depend on `i`.

**The case `m = 4`** (`h4lift_isOLH`).  The 24 arrangements of `-3, -1, 1, 3` are the vectors
`c₁ h₁ + c₂ h₂ + c₃ h₃`, where `h₁ = (1,1,-1,-1)`, `h₂ = (1,-1,1,-1)`, `h₃ = (1,-1,-1,1)` and
`(c₁, c₂, c₃)` runs over the 24 signed permutations of `(2, 1, 0)` (`h4_perm`), and inner products are
multiplied by 4 (`h4_dot`).  So a matrix `C` with `3 m` rows and `k` columns, whose blocks of three rows
are signed permutations of `(2, 1, 0)` and whose columns are orthogonal (`IsH4Coeff m k C`), turns an
orthogonal Latin hypercube with `m` runs and `k` columns into one with `4 m` runs and `k` columns.

**Four such matrices**: 7 columns for `m = 7` and 15 columns for `m = 15`, built from doubly regular
tournaments of orders 7 and 15 (`c7_ok`, `c15_ok`), and 4 columns for `m = 3` and 5 columns for `m = 5`,
found by computer search (`c3_ok`, `c5_ok`).

Core Lean 4 only, checked with Lean 4.36.0.  No `sorry`, no `native_decide`.
-/

namespace OLH

/-! ## The twisted direct product -/

/-- Entry of the twisted product in row `idx = i * m + l` and column `j`. -/
def tprodEntry (m : Nat) (L : List (List Int)) (U : Nat → Nat → Nat → Int) (idx j : Nat) : Int :=
  U (idx / m) j (idx % m) + (m : Int) * (L.getD (idx / m) []).getD j 0

/-- The twisted product design. -/
def tprodOLH (n₁ m k : Nat) (L : List (List Int)) (U : Nat → Nat → Nat → Int) : List (List Int) :=
  mkRows (n₁ * m) k (tprodEntry m L U)

theorem tprodEntry_block (m : Nat) (L : List (List Int)) (U : Nat → Nat → Nat → Int)
    (i l j : Nat) (hl : l < m) :
    tprodEntry m L U (i * m + l) j = U i j l + (m : Int) * (L.getD i []).getD j 0 := by
  simp only [tprodEntry, digit_div hl, digit_mod hl]

theorem sumTo_add_fun (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [ih]; omega

/-- **The twisted direct product.** -/
theorem tprod_isOLH {n₁ m k : Nat} {L : List (List Int)} {U : Nat → Nat → Nat → Int}
    (hL : IsOLH n₁ k L)
    (hU : ∀ i, i < n₁ → ∀ j, j < k →
      ((List.range m).map (fun l : Nat => U i j l)).Perm (levels m))
    (hUorth : ∀ j₁, j₁ < k → ∀ j₂, j₂ < k → j₁ ≠ j₂ →
      sumTo n₁ (fun i => sumTo m (fun l : Nat => U i j₁ l * U i j₂ l)) = 0) :
    IsOLH (n₁ * m) k (tprodOLH n₁ m k L U) := by
  obtain ⟨hLlen, _, hLperm, hLorth⟩ := hL
  have hLcol : ∀ j, col L j = (List.range n₁).map (fun i => (L.getD i []).getD j 0) := by
    intro j
    unfold col
    rw [map_eq_map_range (fun r : List Int => r.getD j 0) [] L, hLlen]
  have hcol : ∀ j, j < k → col (tprodOLH n₁ m k L U) j
      = (List.range n₁).flatMap (fun i => (List.range m).map (fun l : Nat =>
          U i j l + (m : Int) * (L.getD i []).getD j 0)) := by
    intro j hj
    unfold tprodOLH
    rw [col_mkRows _ _ _ _ hj, map_range_mul]
    have : ∀ i : Nat, (List.range m).map (fun l : Nat => tprodEntry m L U (i * m + l) j)
        = (List.range m).map (fun l : Nat => U i j l + (m : Int) * (L.getD i []).getD j 0) := by
      intro i
      apply List.map_congr_left
      intro l hl
      exact tprodEntry_block m L U i l j (List.mem_range.mp hl)
    simp only [this]
  -- every block sums to zero
  have hUsum : ∀ i, i < n₁ → ∀ j, j < k → sumTo m (fun l : Nat => U i j l) = 0 := by
    intro i hi j hj
    rw [← rsum_map_range, rsum_perm (hU i hi j hj)]
    unfold levels
    rw [rsum_map_range]
    exact sumTo_beta m
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [tprodOLH, mkRows]
  · intro r hr
    simp only [tprodOLH, mkRows, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · intro j hj
    rw [hcol j hj]
    have hblock : ∀ i, i < n₁ → ∀ c : Int,
        ((List.range m).map (fun l : Nat => U i j l + c)).Perm
        ((List.range m).map (fun l : Nat => (2 * (l : Int) - ((m : Int) - 1)) + c)) := by
      intro i hi c
      have h := (hU i hi j hj).map (fun x : Int => x + c)
      simp only [levels, List.map_map] at h
      exact h
    have h1 := perm_flatMap_pointwise
      (fun i => (List.range m).map (fun l : Nat => U i j l + (m : Int) * (L.getD i []).getD j 0))
      (fun i => (List.range m).map (fun l : Nat =>
          (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (L.getD i []).getD j 0))
      (List.range n₁)
      (fun i hi => hblock i (List.mem_range.mp hi) _)
    have h2 : (List.range n₁).flatMap (fun i => (List.range m).map (fun l : Nat =>
          (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (L.getD i []).getD j 0))
        = (col L j).flatMap (fun lam => (List.range m).map
            (fun l : Nat => (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * lam)) := by
      rw [hLcol j, List.flatMap_map]
    have h3 := List.Perm.flatMap_right (fun lam : Int => (List.range m).map
        (fun l : Nat => (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * lam)) (hLperm j hj)
    rw [levels_mul] at h3
    exact h1.trans (h2 ▸ h3)
  · intro j₁ hj₁ j₂ hj₂ hne
    unfold tprodOLH
    rw [col_mkRows _ _ _ _ hj₁, col_mkRows _ _ _ _ hj₂, dot_map_range, sumTo_mul]
    have hLdot : sumTo n₁ (fun i => (L.getD i []).getD j₁ 0 * (L.getD i []).getD j₂ 0) = 0 := by
      rw [← dot_map_range, ← hLcol j₁, ← hLcol j₂]
      exact hLorth j₁ hj₁ j₂ hj₂ hne
    have hblock : ∀ i, i < n₁ →
        sumTo m (fun l : Nat => tprodEntry m L U (i * m + l) j₁ * tprodEntry m L U (i * m + l) j₂)
          = sumTo m (fun l : Nat => U i j₁ l * U i j₂ l)
            + ((m : Int) * (m : Int) * (m : Int))
              * ((L.getD i []).getD j₁ 0 * (L.getD i []).getD j₂ 0) := by
      intro i hi
      rw [sumTo_congr (fun l hl => by
        rw [tprodEntry_block m L U i l j₁ hl, tprodEntry_block m L U i l j₂ hl])]
      have e₁ := hUsum i hi j₁ hj₁
      have e₂ := hUsum i hi j₂ hj₂
      rw [sumTo_shift_mul, e₁, e₂]
      grind
    rw [sumTo_congr hblock, sumTo_add_fun, sumTo_const_mul, hLdot, hUorth j₁ hj₁ j₂ hj₂ hne]
    simp

/-! ## The case of four runs: the basis `h₁, h₂, h₃` -/

/-- Entry `a` of `c₁ h₁ + c₂ h₂ + c₃ h₃`, with `h₁ = (1,1,-1,-1)`, `h₂ = (1,-1,1,-1)`,
`h₃ = (1,-1,-1,1)`. -/
def h4 (c₁ c₂ c₃ : Int) (a : Nat) : Int :=
  if a = 0 then c₁ + c₂ + c₃
  else if a = 1 then c₁ - c₂ - c₃
  else if a = 2 then -c₁ + c₂ - c₃
  else -c₁ - c₂ + c₃

/-- The 24 signed permutations of `(2, 1, 0)`. -/
def signedPerms210 : List (Int × Int × Int) :=
  [(2, 1, 0), (2, -1, 0), (-2, 1, 0), (-2, -1, 0), (2, 0, 1), (2, 0, -1), (-2, 0, 1), (-2, 0, -1),
   (1, 2, 0), (1, -2, 0), (-1, 2, 0), (-1, -2, 0), (0, 2, 1), (0, 2, -1), (0, -2, 1), (0, -2, -1),
   (1, 0, 2), (1, 0, -2), (-1, 0, 2), (-1, 0, -2), (0, 1, 2), (0, 1, -2), (0, -1, 2), (0, -1, -2)]

/-- Each of them gives an arrangement of the four levels `-3, -1, 1, 3`. -/
theorem h4_perm : ∀ t ∈ signedPerms210,
    ((List.range 4).map (fun a : Nat => h4 t.1 t.2.1 t.2.2 a)).Perm (levels 4) := by
  decide +kernel

/-- The 24 arrangements obtained are all different, so every arrangement of the four levels occurs. -/
theorem h4_all : (signedPerms210.map (fun t => (List.range 4).map (fun a : Nat => h4 t.1 t.2.1 t.2.2 a))).Nodup
    ∧ signedPerms210.length = 24 := by
  decide +kernel

/-- Inner products are multiplied by 4. -/
theorem h4_dot (c₁ c₂ c₃ d₁ d₂ d₃ : Int) :
    sumTo 4 (fun a : Nat => h4 c₁ c₂ c₃ a * h4 d₁ d₂ d₃ a)
      = 4 * (c₁ * d₁ + c₂ * d₂ + c₃ * d₃) := by
  simp [sumTo, h4]
  grind

/-! ## The lift from `m` runs to `4 m` runs -/

/-- Entry of `C` in block `i`, place `p`, column `j`. -/
def cEntry (C : List (List Int)) (i j p : Nat) : Int := (C.getD (3 * i + p) []).getD j 0

/-- `(a, b, c)` is a signed permutation of `(2, 1, 0)`, as a Boolean test. -/
def isSP (a b c : Int) : Bool :=
  signedPerms210.any (fun t => t.1 == a && t.2.1 == b && t.2.2 == c)

theorem mem_of_isSP {a b c : Int} (h : isSP a b c = true) : (a, b, c) ∈ signedPerms210 := by
  unfold isSP at h
  rw [List.any_eq_true] at h
  obtain ⟨t, ht, h⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e : t = (a, b, c) := by
    obtain ⟨x, y, z⟩ := t
    simp_all
  exact e ▸ ht

/-- `C` has `3 m` rows and `k` columns.  In every column each block of three rows is a signed
permutation of `(2, 1, 0)`, and distinct columns are orthogonal. -/
def IsH4Coeff (m k : Nat) (C : List (List Int)) : Prop :=
  (∀ i, i < m → ∀ j, j < k → isSP (cEntry C i j 0) (cEntry C i j 1) (cEntry C i j 2) = true)
  ∧ (∀ j₁, j₁ < k → ∀ j₂, j₂ < k → j₁ ≠ j₂ →
      sumTo m (fun i => cEntry C i j₁ 0 * cEntry C i j₂ 0 + cEntry C i j₁ 1 * cEntry C i j₂ 1
        + cEntry C i j₁ 2 * cEntry C i j₂ 2) = 0)

/-- Fewer columns. -/
theorem IsH4Coeff.mono {m k k' : Nat} {C : List (List Int)} (h : IsH4Coeff m k C) (hk : k' ≤ k) :
    IsH4Coeff m k' C :=
  ⟨fun i hi j hj => h.1 i hi j (by omega),
   fun j₁ hj₁ j₂ hj₂ hne => h.2 j₁ (by omega) j₂ (by omega) hne⟩

/-- The lifted design: row `(i, a)`, column `j` holds `4 L i j + Σ_p C (3 i + p) j * h_p a`. -/
def h4lift (m k : Nat) (L C : List (List Int)) : List (List Int) :=
  tprodOLH m 4 k L (fun i j a => h4 (cEntry C i j 0) (cEntry C i j 1) (cEntry C i j 2) a)

/-- **The lift.**  An orthogonal Latin hypercube with `m` runs and `k` columns and a matrix `C` as
above give an orthogonal Latin hypercube with `4 m` runs and `k` columns. -/
theorem h4lift_isOLH {m k : Nat} {L C : List (List Int)} (hL : IsOLH m k L) (hC : IsH4Coeff m k C) :
    IsOLH (m * 4) k (h4lift m k L C) := by
  obtain ⟨hblk, horth⟩ := hC
  apply tprod_isOLH hL
  · intro i hi j hj
    exact h4_perm _ (mem_of_isSP (hblk i hi j hj))
  · intro j₁ hj₁ j₂ hj₂ hne
    rw [sumTo_congr (fun i _ => h4_dot _ _ _ _ _ _), sumTo_const_mul, horth j₁ hj₁ j₂ hj₂ hne]
    rfl

/-- The lift as an existence statement: `k*(4 m) ≥ min (k*(m)) (ψ(m))`. -/
theorem exists_h4lift {m k : Nat} (h₁ : ∃ L : List (List Int), IsOLH m k L)
    (h₂ : ∃ C : List (List Int), IsH4Coeff m k C) :
    ∃ D : List (List Int), IsOLH (4 * m) k D := by
  obtain ⟨L, hL⟩ := h₁
  obtain ⟨C, hC⟩ := h₂
  exact ⟨h4lift m k L C, Nat.mul_comm m 4 ▸ h4lift_isOLH hL hC⟩

/-! ## Two matrices `C` from doubly regular tournaments -/

/-- 21 rows and 7 columns: blocks `(1, 2, 0)` on the diagonal, `(2, 1, 0)` where the Paley tournament
of order 7 has an arc from the row to the column, `(-2, 0, 1)` elsewhere. -/
def c7 : List (List Int) :=
  [[1, 2, 2, -2, 2, -2, -2],
   [2, 1, 1, 0, 1, 0, 0],
   [0, 0, 0, 1, 0, 1, 1],
   [-2, 1, 2, 2, -2, 2, -2],
   [0, 2, 1, 1, 0, 1, 0],
   [1, 0, 0, 0, 1, 0, 1],
   [-2, -2, 1, 2, 2, -2, 2],
   [0, 0, 2, 1, 1, 0, 1],
   [1, 1, 0, 0, 0, 1, 0],
   [2, -2, -2, 1, 2, 2, -2],
   [1, 0, 0, 2, 1, 1, 0],
   [0, 1, 1, 0, 0, 0, 1],
   [-2, 2, -2, -2, 1, 2, 2],
   [0, 1, 0, 0, 2, 1, 1],
   [1, 0, 1, 1, 0, 0, 0],
   [2, -2, 2, -2, -2, 1, 2],
   [1, 0, 1, 0, 0, 2, 1],
   [0, 1, 0, 1, 1, 0, 0],
   [2, 2, -2, 2, -2, -2, 1],
   [1, 1, 0, 1, 0, 0, 2],
   [0, 0, 1, 0, 1, 1, 0]]

set_option maxRecDepth 100000 in
theorem c7_ok : IsH4Coeff 7 7 c7 := by
  unfold IsH4Coeff
  decide +kernel

/-- 45 rows and 15 columns: blocks `(1, -2, 0)` on the diagonal, `(2, 1, 0)` and `(-2, 0, 1)` off it,
following a doubly regular tournament of order 15. -/
def c15 : List (List Int) :=
  [[1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2],
   [-2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
   [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
   [2, 1, -2, -2, 2, 2, -2, -2, 2, 2, -2, -2, 2, 2, -2],
   [1, -2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0],
   [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1],
   [-2, 2, 1, -2, -2, 2, 2, -2, -2, 2, 2, -2, -2, 2, 2],
   [0, 1, -2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
   [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
   [2, 2, 2, 1, -2, -2, -2, -2, 2, 2, 2, 2, -2, -2, -2],
   [1, 1, 1, -2, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1],
   [-2, -2, 2, 2, 1, 2, -2, -2, -2, -2, 2, 2, 2, 2, -2],
   [0, 0, 1, 1, -2, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0],
   [1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1],
   [2, -2, -2, 2, -2, 1, 2, -2, 2, -2, -2, 2, -2, 2, 2],
   [1, 0, 0, 1, 0, -2, 1, 0, 1, 0, 0, 1, 0, 1, 1],
   [0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0],
   [-2, 2, -2, 2, 2, -2, 1, -2, -2, 2, -2, 2, 2, -2, 2],
   [0, 1, 0, 1, 1, 0, -2, 0, 0, 1, 0, 1, 1, 0, 1],
   [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0],
   [2, 2, 2, 2, 2, 2, 2, 1, -2, -2, -2, -2, -2, -2, -2],
   [1, 1, 1, 1, 1, 1, 1, -2, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1],
   [-2, -2, 2, -2, 2, -2, 2, 2, 1, 2, -2, 2, -2, 2, -2],
   [0, 0, 1, 0, 1, 0, 1, 1, -2, 1, 0, 1, 0, 1, 0],
   [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1],
   [2, -2, -2, -2, 2, 2, -2, 2, -2, 1, 2, 2, -2, -2, 2],
   [1, 0, 0, 0, 1, 1, 0, 1, 0, -2, 1, 1, 0, 0, 1],
   [0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0],
   [-2, 2, -2, -2, -2, 2, 2, 2, 2, -2, 1, 2, 2, -2, -2],
   [0, 1, 0, 0, 0, 1, 1, 1, 1, 0, -2, 1, 1, 0, 0],
   [1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1],
   [2, 2, 2, -2, -2, -2, -2, 2, -2, -2, -2, 1, 2, 2, 2],
   [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, -2, 1, 1, 1],
   [0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0],
   [-2, -2, 2, 2, -2, 2, -2, 2, 2, 2, -2, -2, 1, -2, 2],
   [0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, -2, 0, 1],
   [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0],
   [2, -2, -2, 2, -2, -2, 2, 2, -2, 2, 2, -2, 2, 1, -2],
   [1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, -2, 0],
   [0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1],
   [-2, 2, -2, 2, 2, -2, -2, 2, 2, -2, 2, -2, -2, 2, 1],
   [0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, -2],
   [1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c15_ok : IsH4Coeff 15 15 c15 := by
  unfold IsH4Coeff
  decide +kernel

/-! ## Two smaller matrices `C`, found by computer search -/

/-- 9 rows and 4 columns, so `ψ(3) ≥ 4`. -/
def c3 : List (List Int) :=
  [[2, -2, -1, -1],
   [1, -1, 0, 0],
   [0, 0, -2, -2],
   [2, 0, -1, 2],
   [1, 1, 0, 0],
   [0, -2, 2, -1],
   [2, 1, 2, 0],
   [1, 2, 0, -2],
   [0, 0, -1, 1]]

theorem c3_ok : IsH4Coeff 3 4 c3 := by
  unfold IsH4Coeff
  decide +kernel

/-- 15 rows and 5 columns, so `ψ(5) ≥ 5`. -/
def c5 : List (List Int) :=
  [[2, 1, 1, -2, -2],
   [0, -2, 0, -1, 1],
   [1, 0, 2, 0, 0],
   [1, 0, -1, 0, 0],
   [0, 1, 0, -1, 2],
   [2, 2, -2, 2, 1],
   [2, 1, -1, -1, 0],
   [-1, 0, 0, 0, -1],
   [0, -2, -2, 2, -2],
   [0, -1, -2, -2, 0],
   [1, 0, 0, 0, -2],
   [-2, 2, 1, 1, -1],
   [-2, 2, -2, -1, 0],
   [-1, 0, -1, -2, -1],
   [0, 1, 0, 0, -2]]

theorem c5_ok : IsH4Coeff 5 5 c5 := by
  unfold IsH4Coeff
  decide +kernel

/-- `ψ(7) ≥ 7` and `ψ(15) ≥ 15`. -/
theorem exists_h4coeff_7 : ∃ C : List (List Int), IsH4Coeff 7 7 C := ⟨c7, c7_ok⟩
theorem exists_h4coeff_15 : ∃ C : List (List Int), IsH4Coeff 15 15 C := ⟨c15, c15_ok⟩

/-- An instance of the lift: the design with 15 runs and 10 columns gives one with 60 runs and 10
columns.  (The paper has designs with 60 runs and many more columns; this only exercises the lift.) -/
theorem exists_olh_60_10_lift : ∃ D : List (List Int), IsOLH 60 10 D :=
  exists_h4lift (m := 15) (k := 10) ⟨m15, olh_15_10⟩ ⟨c15, c15_ok.mono (by omega)⟩

end OLH

#print axioms OLH.tprod_isOLH
#print axioms OLH.h4lift_isOLH
#print axioms OLH.c3_ok
#print axioms OLH.c5_ok
#print axioms OLH.c7_ok
#print axioms OLH.c15_ok
#print axioms OLH.exists_olh_60_10_lift
