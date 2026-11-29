import OLH_product

/-!
# From an orthogonal array of strength two to an orthogonal Latin hypercube (Lemma 2 of the paper)

An orthogonal array with `s * s` rows, `k` columns and `s` symbols, in which two different columns show
every ordered pair of symbols exactly once (`IsOA`), gives an orthogonal Latin hypercube with `s * s` runs
and `2 * (k / 2)` columns (`oa_isOLH`).  The columns of the array are taken in pairs `(a, b)`; with the
symbols centred, the pair gives the two columns `s a + b` and `-a + s b`.

Core Lean only.
-/

namespace OLH

/-! ## Sums over a rearrangement -/

def rsum : List Int → Int
  | [] => 0
  | x :: xs => x + rsum xs

theorem rsum_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) : rsum l₁ = rsum l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [rsum, ih]
  | swap x y l => simp only [rsum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem rsum_append (a b : List Int) : rsum (a ++ b) = rsum a + rsum b := by
  induction a with
  | nil => simp [rsum]
  | cons x xs ih => simp only [List.cons_append, rsum, ih]; omega

theorem rsum_map_range (n : Nat) (f : Nat → Int) : rsum ((List.range n).map f) = sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, rsum_append, ih]; simp [rsum, sumTo]

/-- A sum over a rearrangement of `0, …, N - 1`. -/
theorem sumTo_perm {N : Nat} {φ : Nat → Nat} (h : ((List.range N).map φ).Perm (List.range N))
    (g : Nat → Int) : sumTo N (fun i => g (φ i)) = sumTo N g := by
  rw [← rsum_map_range, ← rsum_map_range]
  have h' := h.map g
  rw [List.map_map] at h'
  exact rsum_perm h'

theorem sumTo_const_mul (n : Nat) (a : Int) (f : Nat → Int) :
    sumTo n (fun i => a * f i) = a * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [ih]; grind

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih]; rfl

theorem sumTo_bilin (n : Nat) (a b d e : Nat → Int) (α₁ β₁ α₂ β₂ : Int) :
    sumTo n (fun i => (α₁ * a i + β₁ * b i) * (α₂ * d i + β₂ * e i))
      = α₁ * α₂ * sumTo n (fun i => a i * d i) + α₁ * β₂ * sumTo n (fun i => a i * e i)
        + β₁ * α₂ * sumTo n (fun i => b i * d i) + β₁ * β₂ * sumTo n (fun i => b i * e i) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [ih]; grind

/-! ## Two digits in base `s` -/

theorem digit_div {s a b : Nat} (hb : b < s) : (a * s + b) / s = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]
  rfl

theorem digit_mod {s a b : Nat} (hb : b < s) : (a * s + b) % s = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Reversing the second digit rearranges `0, …, s * s - 1`. -/
theorem block_rev_perm (s : Nat) :
    ((List.range (s * s)).map (fun t => (t / s) * s + (s - 1 - t % s))).Perm (List.range (s * s)) := by
  have e1 := map_range_mul s s (fun t => (t / s) * s + (s - 1 - t % s))
  have e2 := map_range_mul s s (fun t => t)
  rw [List.map_id'] at e2
  rw [e1]
  conv => rhs; rw [e2]
  apply perm_flatMap_pointwise
  intro i _
  have e3 : (List.range s).map (fun l : Nat => ((i * s + l) / s) * s + (s - 1 - (i * s + l) % s))
      = ((List.range s).map (fun l : Nat => s - 1 - l)).map (fun l : Nat => i * s + l) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro l hl
    have hl' := List.mem_range.mp hl
    simp only [Function.comp_apply]
    rw [digit_div hl', digit_mod hl']
  rw [e3]
  exact (rev_perm s).map _

/-! ## Orthogonal arrays -/

/-- An orthogonal array of strength two with `s * s` rows, `k` columns and the symbols `0, …, s - 1`:
in two different columns, every ordered pair of symbols occurs in exactly one row. -/
def IsOA (s k : Nat) (B : Nat → Nat → Nat) : Prop :=
  (∀ i, i < s * s → ∀ j, j < k → B i j < s) ∧
  (∀ j₁, j₁ < k → ∀ j₂, j₂ < k → j₁ ≠ j₂ →
    ((List.range (s * s)).map (fun i => B i j₁ * s + B i j₂)).Perm (List.range (s * s)))

/-- The centred value of the symbol `a` among `s` symbols. -/
def cen (s a : Nat) : Int := 2 * (a : Int) - ((s : Int) - 1)

theorem sumTo_cen (s : Nat) : sumTo s (fun a => cen s a) = 0 := sumTo_beta s

section oa
variable {s k : Nat} {B : Nat → Nat → Nat}

/-- A sum over the rows, of a function of two columns, is the sum over all pairs of symbols. -/
theorem oa_sum (h : IsOA s k B) {j₁ j₂ : Nat} (h₁ : j₁ < k) (h₂ : j₂ < k) (hne : j₁ ≠ j₂)
    (g : Nat → Nat → Int) :
    sumTo (s * s) (fun i => g (B i j₁) (B i j₂)) = sumTo s (fun a => sumTo s (fun b => g a b)) := by
  have e1 : sumTo (s * s) (fun i => g (B i j₁) (B i j₂))
      = sumTo (s * s) (fun i => (fun t : Nat => g (t / s) (t % s)) (B i j₁ * s + B i j₂)) := by
    apply sumTo_congr
    intro i hi
    have hb := h.1 i hi j₂ h₂
    simp only [digit_div hb, digit_mod hb]
  rw [e1, sumTo_perm (h.2 j₁ h₁ j₂ h₂ hne) (fun t : Nat => g (t / s) (t % s)), sumTo_mul]
  apply sumTo_congr
  intro a _
  apply sumTo_congr
  intro b hb
  simp only [digit_div hb, digit_mod hb]

/-- Two different columns, centred, are orthogonal. -/
theorem oa_cross (h : IsOA s k B) {j₁ j₂ : Nat} (h₁ : j₁ < k) (h₂ : j₂ < k) (hne : j₁ ≠ j₂) :
    sumTo (s * s) (fun i => cen s (B i j₁) * cen s (B i j₂)) = 0 := by
  rw [oa_sum h h₁ h₂ hne (fun a b => cen s a * cen s b)]
  rw [sumTo_congr (g := fun _ => 0) (fun a _ => by rw [sumTo_const_mul, sumTo_cen]; simp)]
  exact sumTo_zero s

/-- The squared length of a centred column does not depend on the column. -/
theorem oa_sq (h : IsOA s k B) {j₁ j₂ : Nat} (h₁ : j₁ < k) (h₂ : j₂ < k) (hne : j₁ ≠ j₂) :
    sumTo (s * s) (fun i => cen s (B i j₁) * cen s (B i j₁))
      = sumTo s (fun a => sumTo s (fun _ => cen s a * cen s a)) :=
  oa_sum h h₁ h₂ hne (fun a _ => cen s a * cen s a)

end oa

/-! ## The design -/

def oaA (s j : Nat) : Int := if j % 2 = 0 then (s : Int) else -1
def oaB (s j : Nat) : Int := if j % 2 = 0 then 1 else (s : Int)

/-- Column `2p` is `s a + b` and column `2p + 1` is `-a + s b`, where `a` and `b` are the centred
columns `2p` and `2p + 1` of the array. -/
def oaEntry (s : Nat) (B : Nat → Nat → Nat) (i j : Nat) : Int :=
  oaA s j * cen s (B i (j - j % 2)) + oaB s j * cen s (B i (j - j % 2 + 1))

theorem levels_eq (n : Nat) :
    levels n = (List.range n).map (fun t : Nat => 2 * (t : Int) - ((n : Int) - 1)) := rfl

/-- **Lemma 2.** -/
theorem oa_isOLH {s k : Nat} {B : Nat → Nat → Nat} (h : IsOA s k B) :
    IsOLH (s * s) (2 * (k / 2)) (mkRows (s * s) (2 * (k / 2)) (oaEntry s B)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mkRows]
  · intro r hr
    simp only [mkRows, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · intro j hj
    rw [col_mkRows _ _ _ _ hj, levels_eq]
    rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
    · -- even column: `s a + b`
      have hj1 : j + 1 < k := by omega
      have hjk : j < k := by omega
      have e : (List.range (s * s)).map (fun i => oaEntry s B i j)
          = ((List.range (s * s)).map (fun i => B i j * s + B i (j + 1))).map
              (fun t : Nat => 2 * (t : Int) - (((s * s : Nat) : Int) - 1)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, oaEntry, oaA, oaB, hpar, if_pos, cen, Nat.sub_zero]
        push_cast
        grind
      rw [e]
      exact (h.2 j hjk (j + 1) hj1 (by omega)).map _
    · -- odd column: `-a + s b`
      obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
      have hp : p < k := by omega
      have hp1 : p + 1 < k := by omega
      have e : (List.range (s * s)).map (fun i => oaEntry s B i (p + 1))
          = (((List.range (s * s)).map (fun i => B i (p + 1) * s + B i p)).map
              (fun t => (t / s) * s + (s - 1 - t % s))).map
              (fun t : Nat => 2 * (t : Int) - (((s * s : Nat) : Int) - 1)) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        have ha := h.1 i hi' p hp
        have e1 : (p + 1) - (p + 1) % 2 = p := by omega
        have e2 : ¬ (p + 1) % 2 = 0 := by omega
        simp only [Function.comp_apply, oaEntry, oaA, oaB, e1, e2, if_false, cen, digit_div ha, digit_mod ha]
        have e3 : ((s - 1 - B i p : Nat) : Int) = (s : Int) - 1 - (B i p : Int) := by omega
        push_cast
        rw [e3]
        grind
      rw [e]
      exact (((h.2 (p + 1) hp1 p hp (by omega)).map _).trans (block_rev_perm s)).map _
  · intro j₁ hj₁ j₂ hj₂ hne
    rw [col_mkRows _ _ _ _ hj₁, col_mkRows _ _ _ _ hj₂, dot_map_range]
    simp only [oaEntry]
    rw [sumTo_bilin]
    have hu₁ : j₁ - j₁ % 2 < k := by omega
    have hv₁ : j₁ - j₁ % 2 + 1 < k := by omega
    have hu₂ : j₂ - j₂ % 2 < k := by omega
    have hv₂ : j₂ - j₂ % 2 + 1 < k := by omega
    by_cases hu : j₁ - j₁ % 2 = j₂ - j₂ % 2
    · -- the two columns of one pair
      rw [← hu]
      rw [oa_cross h hu₁ hv₁ (by omega), oa_cross h hv₁ hu₁ (by omega),
        oa_sq h hu₁ hv₁ (by omega), oa_sq h hv₁ hu₁ (by omega)]
      have hpar : (j₁ % 2 = 0 ∧ j₂ % 2 = 1) ∨ (j₁ % 2 = 1 ∧ j₂ % 2 = 0) := by omega
      rcases hpar with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> simp [oaA, oaB, p1, p2] <;> grind
    · rw [oa_cross h hu₁ hu₂ hu, oa_cross h hu₁ hv₂ (by omega), oa_cross h hv₁ hu₂ (by omega),
        oa_cross h hv₁ hv₂ (by omega)]
      simp

/-- Lemma 2 as an existence statement. -/
theorem exists_of_oa {s k : Nat} (h : ∃ B : Nat → Nat → Nat, IsOA s k B) :
    ∃ D : List (List Int), IsOLH (s * s) (2 * (k / 2)) D :=
  let ⟨_, hB⟩ := h
  ⟨_, oa_isOLH hB⟩

#print axioms oa_isOLH

end OLH
