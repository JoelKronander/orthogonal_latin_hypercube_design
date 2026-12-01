import Theorem4.OrthogonalArray

/-!
# Theorem 4 (b): a lift from `m` runs to `4 m` runs

**Twisted direct product** (`tprod_isOLH`).  Let `L` be an orthogonal Latin hypercube with `n₁` runs and
`k` columns in the integer scaling.  For every row `i < n₁` and column `j < k` let `U i j` be an
arrangement of the levels of an `m`-run design, and suppose that for `j₁ ≠ j₂`

    Σ_i Σ_l  U i j₁ l * U i j₂ l = 0.

Then the design with the `n₁ m` rows `(i, l)` and the entries `U i j l + m * L i j` is an orthogonal
Latin hypercube with `n₁ m` runs and `k` columns.

**The case `m = 4`** (`h4lift_isOLH`).  The 24 arrangements of `-3, -1, 1, 3` are the vectors
`c₁ h₁ + c₂ h₂ + c₃ h₃`, where `h₁ = (1,1,-1,-1)`, `h₂ = (1,-1,1,-1)`, `h₃ = (1,-1,-1,1)` and
`(c₁, c₂, c₃)` runs over the 24 signed permutations of `(2, 1, 0)` (`h4_perm`), and inner products are
multiplied by 4 (`h4_dot`).  So a matrix `C` with `3 m` rows and `k` columns, whose blocks of three rows
are signed permutations of `(2, 1, 0)` and whose columns are orthogonal (`IsH4Coeff m k C`), turns an
orthogonal Latin hypercube with `m` runs and `k` columns into one with `4 m` runs and `k` columns.

Core Lean only.
-/

namespace OLH

/-! ## The twisted direct product -/

/-- A sum of products of two shifted sequences. -/
theorem sumTo_shift_mul (t : Nat) (x y : Nat → Int) (c d : Int) :
    sumTo t (fun l => (x l + c) * (y l + d))
      = sumTo t (fun l => x l * y l) + d * sumTo t x + c * sumTo t y + (t : Int) * (c * d) := by
  induction t with
  | zero => simp [sumTo]
  | succ t ih =>
    simp only [sumTo]
    rw [ih]
    push_cast
    grind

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

end OLH
