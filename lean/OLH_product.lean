import OLH

/-!
# The product construction in general (Proposition 3 of the paper)

Let `L` be an orthogonal Latin hypercube with `n₁` runs and `k` columns, let `A` be an `n₁ × k` matrix of
signs with orthogonal columns, and let `m ≥ 1`.  The design with the `n₁ m` rows `(i, l)`, `i < n₁`,
`l < m`, and the entries

    A i j * (2 l - (m - 1)) + m * L i j

is an orthogonal Latin hypercube with `n₁ m` runs and `k` columns (`prod_isOLH`).

Core Lean only.  The statement is the special case of Lin, Bingham, Sitter and Tang (2010) used in the
paper; before this file Lean had it only for seven instances, each checked by evaluation.
-/

namespace OLH

/-! ## Sums over `0, …, n-1` -/

/-- `f 0 + f 1 + … + f (n-1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_lin (n : Nat) (f g : Nat → Int) (a b : Int) :
    sumTo n (fun i => a * f i + b * g i) = a * sumTo n f + b * sumTo n g := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [ih]; grind

theorem sumTo_add (a b : Nat) (f : Nat → Int) :
    sumTo (a + b) f = sumTo a f + sumTo b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumTo]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h]
    simp only [sumTo]
    rw [ih]; omega

theorem sumTo_mul (a m : Nat) (f : Nat → Int) :
    sumTo (a * m) f = sumTo a (fun i => sumTo m (fun l : Nat => f (i * m + l))) := by
  induction a with
  | zero => simp [sumTo]
  | succ a ih =>
    rw [Nat.succ_mul, sumTo_add, ih]
    simp only [sumTo]

/-- Expansion of a sum of products of two affine functions of the same sequence. -/
theorem sumTo_quad (t : Nat) (b : Nat → Int) (a1 c1 a2 c2 : Int) :
    sumTo t (fun l : Nat => (a1 * b l + c1) * (a2 * b l + c2))
      = a1 * a2 * sumTo t (fun l : Nat => b l * b l) + (a1 * c2 + c1 * a2) * sumTo t b
        + (t : Int) * (c1 * c2) := by
  induction t with
  | zero => simp [sumTo]
  | succ t ih =>
    simp only [sumTo]
    rw [ih]
    push_cast
    grind

theorem sumTo_affine (t : Nat) (c : Int) :
    sumTo t (fun l : Nat => 2 * (l : Int) - c) = (t : Int) * ((t : Int) - 1) - (t : Int) * c := by
  induction t with
  | zero => simp [sumTo]
  | succ t ih =>
    simp only [sumTo]
    rw [ih]
    push_cast
    grind

/-- The levels of an `m`-run design sum to zero. -/
theorem sumTo_beta (m : Nat) : sumTo m (fun l : Nat => 2 * (l : Int) - ((m : Int) - 1)) = 0 := by
  rw [sumTo_affine]; grind

/-! ## Inner products of columns given by functions -/

theorem dot_append_eq : ∀ (a c b d : List Int), a.length = c.length →
    dot (a ++ b) (c ++ d) = dot a c + dot b d
  | [], [], b, d, _ => by simp [dot]
  | x :: a, y :: c, b, d, h => by
      have h' : a.length = c.length := by simpa using h
      simp only [List.cons_append, dot, dot_append_eq a c b d h']
      omega
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem dot_map_range (n : Nat) (f g : Nat → Int) :
    dot ((List.range n).map f) ((List.range n).map g) = sumTo n (fun i => f i * g i) := by
  induction n with
  | zero => simp [dot, sumTo]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, dot_append_eq _ _ _ _ (by simp), ih]
    simp [dot, sumTo]

/-- The design with `n` rows and `k` columns whose entry in row `i` and column `j` is `f i j`. -/
def mkRows (n k : Nat) (f : Nat → Nat → Int) : List (List Int) :=
  (List.range n).map (fun i => (List.range k).map (fun j => f i j))

theorem col_mkRows (n k : Nat) (f : Nat → Nat → Int) (j : Nat) (hj : j < k) :
    col (mkRows n k f) j = (List.range n).map (fun i => f i j) := by
  unfold col mkRows
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

/-- A list mapped by `g` is the range of its indices mapped by `g ∘ getD`. -/
theorem map_eq_map_range {α β : Type} (g : α → β) (d : α) :
    ∀ L : List α, L.map g = (List.range L.length).map (fun i => g (L.getD i d))
  | [] => rfl
  | x :: xs => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map,
        map_eq_map_range g d xs]
      simp [Function.comp_def]

/-! ## Permutation lemmas -/

theorem perm_flatMap_pointwise {α β : Type} (f g : α → List β) :
    ∀ l : List α, (∀ a, a ∈ l → (f a).Perm (g a)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.flatMap_cons]
      exact (h x (by simp)).append (perm_flatMap_pointwise f g xs (fun a ha => h a (by simp [ha])))

/-- `m-1, m-2, …, 0` is a rearrangement of `0, …, m-1`. -/
theorem rev_perm : ∀ m : Nat, ((List.range m).map (fun l : Nat => m - 1 - l)).Perm (List.range m)
  | 0 => by simp
  | m + 1 => by
      have ih := rev_perm m
      have h1 : (List.range (m + 1)).map (fun l : Nat => m + 1 - 1 - l)
          = ((List.range m).map (fun l : Nat => m - 1 - l)).map Nat.succ ++ [0] := by
        rw [List.range_succ, List.map_append, List.map_map]
        congr 1
        · apply List.map_congr_left
          intro l hl
          have := List.mem_range.mp hl
          simp only [Function.comp_apply]
          omega
        · simp
      rw [h1, List.range_succ_eq_map]
      exact List.perm_append_comm.trans ((ih.map Nat.succ).cons 0)

/-- `range (a * m)`, cut into `a` blocks of length `m`. -/
theorem map_range_mul {β : Type} (a m : Nat) (g : Nat → β) :
    (List.range (a * m)).map g
      = (List.range a).flatMap (fun i => (List.range m).map (fun l : Nat => g (i * m + l))) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append]
    simp [List.map_map, Function.comp_def]

/-! ## The product construction -/

/-- A matrix of signs with orthogonal columns (`n` rows, `k` columns). -/
def IsOrthSigns (n k : Nat) (A : Nat → Nat → Int) : Prop :=
  (∀ i, i < n → ∀ j, j < k → A i j = 1 ∨ A i j = -1) ∧
  (∀ j₁, j₁ < k → ∀ j₂, j₂ < k → j₁ ≠ j₂ → sumTo n (fun i => A i j₁ * A i j₂) = 0)

/-- Entry of the product design in row `idx = i * m + l` and column `j`. -/
def prodEntry (m : Nat) (L : List (List Int)) (A : Nat → Nat → Int) (idx j : Nat) : Int :=
  A (idx / m) j * (2 * ((idx % m : Nat) : Int) - ((m : Int) - 1))
    + (m : Int) * (L.getD (idx / m) []).getD j 0

/-- The product design. -/
def prodOLH (n₁ m k : Nat) (L : List (List Int)) (A : Nat → Nat → Int) : List (List Int) :=
  mkRows (n₁ * m) k (prodEntry m L A)

theorem prodEntry_block (m : Nat) (L : List (List Int)) (A : Nat → Nat → Int) (i l j : Nat)
    (hl : l < m) :
    prodEntry m L A (i * m + l) j
      = A i j * (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (L.getD i []).getD j 0 := by
  have hd : (i * m + l) / m = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl, Nat.zero_add]
  have hm : (i * m + l) % m = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  simp only [prodEntry, hd, hm]

/-- One block of a column, with the sign removed. -/
theorem sign_block_perm (m : Nat) (a c : Int) (ha : a = 1 ∨ a = -1) :
    ((List.range m).map (fun l : Nat => a * (2 * (l : Int) - ((m : Int) - 1)) + c)).Perm
      ((List.range m).map (fun l : Nat => (2 * (l : Int) - ((m : Int) - 1)) + c)) := by
  rcases ha with rfl | rfl
  · simp
  · have h := (rev_perm m).map (fun t : Nat => (2 * (t : Int) - ((m : Int) - 1)) + c)
    rw [List.map_map] at h
    have e : (List.range m).map (fun l : Nat => -1 * (2 * (l : Int) - ((m : Int) - 1)) + c)
        = (List.range m).map ((fun t : Nat => (2 * (t : Int) - ((m : Int) - 1)) + c) ∘ (fun l : Nat => m - 1 - l)) := by
      apply List.map_congr_left
      intro l hl
      have := List.mem_range.mp hl
      simp only [Function.comp_apply]
      omega
    rw [e]
    exact h

/-- The levels for `n₁ m` runs, cut into `n₁` blocks of `m`. -/
theorem levels_mul (n₁ m : Nat) :
    (levels n₁).flatMap (fun lam => (List.range m).map
        (fun l : Nat => (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * lam))
      = levels (n₁ * m) := by
  unfold levels
  rw [List.flatMap_map, map_range_mul]
  have key : ∀ i l : Nat, (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (2 * (i : Int) - ((n₁ : Int) - 1))
      = 2 * ((i * m + l : Nat) : Int) - (((n₁ * m : Nat) : Int) - 1) := by
    intro i l
    push_cast
    grind
  simp only [key]

/-- **Proposition 3 in general.** -/
theorem prod_isOLH {n₁ m k : Nat} {L : List (List Int)} {A : Nat → Nat → Int}
    (hL : IsOLH n₁ k L) (hA : IsOrthSigns n₁ k A) :
    IsOLH (n₁ * m) k (prodOLH n₁ m k L A) := by
  obtain ⟨hLlen, _, hLperm, hLorth⟩ := hL
  obtain ⟨hAsign, hAorth⟩ := hA
  -- column `j` of `L` as a function of the row index
  have hLcol : ∀ j, col L j = (List.range n₁).map (fun i => (L.getD i []).getD j 0) := by
    intro j
    unfold col
    rw [map_eq_map_range (fun r : List Int => r.getD j 0) [] L, hLlen]
  have hcol : ∀ j, j < k → col (prodOLH n₁ m k L A) j
      = (List.range n₁).flatMap (fun i => (List.range m).map (fun l : Nat =>
          A i j * (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (L.getD i []).getD j 0)) := by
    intro j hj
    unfold prodOLH
    rw [col_mkRows _ _ _ _ hj, map_range_mul]
    have : ∀ i : Nat, (List.range m).map (fun l : Nat => prodEntry m L A (i * m + l) j)
        = (List.range m).map (fun l : Nat =>
          A i j * (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (L.getD i []).getD j 0) := by
      intro i
      apply List.map_congr_left
      intro l hl
      exact prodEntry_block m L A i l j (List.mem_range.mp hl)
    simp only [this]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [prodOLH, mkRows]
  · intro r hr
    simp only [prodOLH, mkRows, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · intro j hj
    rw [hcol j hj]
    have h1 := perm_flatMap_pointwise
      (fun i => (List.range m).map (fun l : Nat =>
          A i j * (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (L.getD i []).getD j 0))
      (fun i => (List.range m).map (fun l : Nat =>
          (2 * (l : Int) - ((m : Int) - 1)) + (m : Int) * (L.getD i []).getD j 0))
      (List.range n₁)
      (fun i hi => sign_block_perm m (A i j) _ (hAsign i (List.mem_range.mp hi) j hj))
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
    unfold prodOLH
    rw [col_mkRows _ _ _ _ hj₁, col_mkRows _ _ _ _ hj₂, dot_map_range, sumTo_mul]
    have hblock : ∀ i, i < n₁ → sumTo m (fun l : Nat => prodEntry m L A (i * m + l) j₁ * prodEntry m L A (i * m + l) j₂)
        = sumTo m (fun l : Nat => (2 * (l : Int) - ((m : Int) - 1)) * (2 * (l : Int) - ((m : Int) - 1))) * (A i j₁ * A i j₂)
          + ((m : Int) * (m : Int) * (m : Int)) * ((L.getD i []).getD j₁ 0 * (L.getD i []).getD j₂ 0) := by
      intro i _
      rw [sumTo_congr (fun l hl => by rw [prodEntry_block m L A i l j₁ hl, prodEntry_block m L A i l j₂ hl])]
      rw [sumTo_quad, sumTo_beta]
      grind
    rw [sumTo_congr hblock, sumTo_lin, hAorth j₁ hj₁ j₂ hj₂ hne]
    have hLdot : sumTo n₁ (fun i => (L.getD i []).getD j₁ 0 * (L.getD i []).getD j₂ 0) = 0 := by
      rw [← dot_map_range, ← hLcol j₁, ← hLcol j₂]
      exact hLorth j₁ hj₁ j₂ hj₂ hne
    rw [hLdot]
    simp

/-- The product construction, as an existence statement. -/
theorem exists_prod {n₁ k : Nat} (m : Nat) (h : ∃ L : List (List Int), IsOLH n₁ k L)
    (hA : ∃ A : Nat → Nat → Int, IsOrthSigns n₁ k A) :
    ∃ D : List (List Int), IsOLH (n₁ * m) k D := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨A, hA⟩ := hA
  exact ⟨prodOLH n₁ m k L A, prod_isOLH hL hA⟩

#print axioms prod_isOLH

end OLH
