import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Symbols and the Hasse invariant of a list of lengths

A *symbol* on a field `F` is a function `h : F → F → ℤ` with the five properties of the
Hilbert symbol that the theory of the Hasse invariant uses: its values are `±1`, it is
symmetric, it is multiplicative in the second argument, `h a (-a) = 1` and `h a (1 - a) = 1`.
All properties are asked for non-zero arguments only.

The *Hasse invariant* of a list of non-zero lengths `a₁, …, a_m` is the product of
`h aᵢ aⱼ` over `i < j`.

Main statements:

* `IsSymbol.binary`: if `c = a x² + b y²` and `c d = a b t²`, then `h a b = h c d`
  (two diagonal forms of rank 2 that are equivalent have the same symbol);
* `hasse_perm`: the Hasse invariant does not depend on the order of the list;
* `hasse_append`, `hasse_replicate`: the Hasse invariant of a concatenation and of a
  constant list.

No `sorry`, no axioms beyond the three standard ones of Lean.
-/

namespace OLHHasse

variable {F : Type*} [Field F]

/-- The properties of the Hilbert symbol that the Hasse invariant uses. -/
structure IsSymbol (h : F → F → ℤ) : Prop where
  sq_eq_one : ∀ a b : F, a ≠ 0 → b ≠ 0 → h a b * h a b = 1
  symm : ∀ a b : F, a ≠ 0 → b ≠ 0 → h a b = h b a
  mul_right : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → h a (b * c) = h a b * h a c
  self_neg : ∀ a : F, a ≠ 0 → h a (-a) = 1
  one_sub : ∀ a : F, a ≠ 0 → a ≠ 1 → h a (1 - a) = 1

namespace IsSymbol

variable {h : F → F → ℤ}

theorem mul_left (hs : IsSymbol h) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    h (a * b) c = h a c * h b c := by
  rw [hs.symm (a * b) c (mul_ne_zero ha hb) hc, hs.mul_right c a b hc ha hb,
    hs.symm c a hc ha, hs.symm c b hc hb]

theorem right_one (hs : IsSymbol h) {a : F} (ha : a ≠ 0) : h a 1 = 1 := by
  have h1 := hs.mul_right a 1 1 ha one_ne_zero one_ne_zero
  rw [mul_one] at h1
  exact h1.trans (hs.sq_eq_one a 1 ha one_ne_zero)

theorem left_one (hs : IsSymbol h) {a : F} (ha : a ≠ 0) : h 1 a = 1 := by
  rw [hs.symm 1 a one_ne_zero ha]
  exact hs.right_one ha

theorem right_sq (hs : IsSymbol h) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : h a (c * c) = 1 := by
  rw [hs.mul_right a c c ha hc hc]
  exact hs.sq_eq_one a c ha hc

theorem left_sq (hs : IsSymbol h) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : h (c * c) a = 1 := by
  rw [hs.symm (c * c) a (mul_ne_zero hc hc) ha]
  exact hs.right_sq ha hc

theorem mul_sq_right (hs : IsSymbol h) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    h a (b * (c * c)) = h a b := by
  rw [hs.mul_right a b (c * c) ha hb (mul_ne_zero hc hc), hs.right_sq ha hc, mul_one]

theorem mul_sq_left (hs : IsSymbol h) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    h (a * (c * c)) b = h a b := by
  rw [hs.symm (a * (c * c)) b (mul_ne_zero ha (mul_ne_zero hc hc)) hb,
    hs.mul_sq_right hb ha hc, hs.symm b a hb ha]

theorem pow_right (hs : IsSymbol h) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ k : ℕ, h a (b ^ k) = h a b ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact hs.right_one ha
  | k + 1 => by
      rw [pow_succ, pow_succ, hs.mul_right a (b ^ k) b ha (pow_ne_zero k hb) hb,
        hs.pow_right ha hb k]

/-- `h a a = h a (-1)`. -/
theorem self_eq_neg_one (hs : IsSymbol h) {a : F} (ha : a ≠ 0) : h a a = h a (-1) := by
  have hm : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 := hs.self_neg a ha
  have e : -a = (-1) * a := by ring
  rw [e, hs.mul_right a (-1) a ha hm ha] at h1
  have h3 := hs.sq_eq_one a (-1) ha hm
  linear_combination (-(h a a)) * h3 + (h a (-1)) * h1

/-- A product of two values that equals 1 forces the two values to be equal. -/
theorem eq_of_mul_eq_one (hs : IsSymbol h) {a b c d : F} (hc : c ≠ 0) (hd : d ≠ 0)
    (e : h a b * h c d = 1) : h a b = h c d := by
  have h2 := hs.sq_eq_one c d hc hd
  linear_combination (h c d) * e - (h a b) * h2

/-- **Binary forms.** If `c = a x² + b y²` and `c d = a b t²`, all of `a, b, c, d` non-zero,
then `h a b = h c d`. -/
theorem binary (hs : IsSymbol h) {a b c d x y t : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hrep : c = a * x ^ 2 + b * y ^ 2) (hdisc : c * d = a * b * t ^ 2) :
    h a b = h c d := by
  have ht : t ≠ 0 := by
    rintro rfl
    have h0 : c * d = 0 := by rw [hdisc]; ring
    exact mul_ne_zero hc hd h0
  by_cases hx : x = 0
  · -- `c = b y²` and `d = a (t / y)²`
    have hy : y ≠ 0 := by
      rintro rfl
      apply hc
      rw [hrep, hx]; ring
    have hc' : c = b * (y * y) := by rw [hrep, hx]; ring
    obtain ⟨s, rfl⟩ : ∃ s, s * y = t := ⟨t / y, div_mul_cancel₀ t hy⟩
    have hs0 : s ≠ 0 := left_ne_zero_of_mul ht
    have hd' : d = a * (s * s) := by
      apply mul_left_cancel₀ (mul_ne_zero hb (mul_ne_zero hy hy))
      calc b * (y * y) * d = c * d := by rw [hc']
        _ = a * b * (s * y) ^ 2 := hdisc
        _ = b * (y * y) * (a * (s * s)) := by ring
    rw [hc', hd', hs.mul_sq_left hb (mul_ne_zero ha (mul_ne_zero hs0 hs0)) hy,
      hs.mul_sq_right hb ha hs0, hs.symm b a hb ha]
  · by_cases hy : y = 0
    · -- `c = a x²` and `d = b (t / x)²`
      have hc' : c = a * (x * x) := by rw [hrep, hy]; ring
      obtain ⟨s, rfl⟩ : ∃ s, s * x = t := ⟨t / x, div_mul_cancel₀ t hx⟩
      have hs0 : s ≠ 0 := left_ne_zero_of_mul ht
      have hd' : d = b * (s * s) := by
        apply mul_left_cancel₀ (mul_ne_zero ha (mul_ne_zero hx hx))
        calc a * (x * x) * d = c * d := by rw [hc']
          _ = a * b * (s * x) ^ 2 := hdisc
          _ = a * (x * x) * (b * (s * s)) := by ring
      rw [hc', hd', hs.mul_sq_left ha (mul_ne_zero hb (mul_ne_zero hs0 hs0)) hx,
        hs.mul_sq_right ha hb hs0]
    · -- the general case: `u + (1 - u) = 1` with `u = a x² / c`
      obtain ⟨xc, rfl⟩ : ∃ xc, xc * c = x := ⟨x / c, div_mul_cancel₀ x hc⟩
      obtain ⟨yc, rfl⟩ : ∃ yc, yc * c = y := ⟨y / c, div_mul_cancel₀ y hc⟩
      obtain ⟨tc, rfl⟩ : ∃ tc, tc * c = t := ⟨t / c, div_mul_cancel₀ t hc⟩
      have hxc0 : xc ≠ 0 := left_ne_zero_of_mul hx
      have hyc0 : yc ≠ 0 := left_ne_zero_of_mul hy
      have htc0 : tc ≠ 0 := left_ne_zero_of_mul ht
      have hac : a * c ≠ 0 := mul_ne_zero ha hc
      have hbc : b * c ≠ 0 := mul_ne_zero hb hc
      have e1 : a * c * (xc * xc) + b * c * (yc * yc) = 1 := by
        apply mul_left_cancel₀ hc
        calc c * (a * c * (xc * xc) + b * c * (yc * yc))
            = a * (xc * c) ^ 2 + b * (yc * c) ^ 2 := by ring
          _ = c := hrep.symm
          _ = c * 1 := (mul_one c).symm
      have hU0 : a * c * (xc * xc) ≠ 0 := mul_ne_zero hac (mul_ne_zero hxc0 hxc0)
      have hV0 : b * c * (yc * yc) ≠ 0 := mul_ne_zero hbc (mul_ne_zero hyc0 hyc0)
      have hV : 1 - a * c * (xc * xc) = b * c * (yc * yc) := by
        linear_combination -e1
      have hU1 : a * c * (xc * xc) ≠ 1 := by
        intro h1
        apply hV0
        rw [← hV, h1, sub_self]
      have key := hs.one_sub _ hU0 hU1
      rw [hV, hs.mul_sq_left hac hV0 hxc0, hs.mul_sq_right hac hbc hyc0,
        hs.mul_left ha hc hbc, hs.mul_right a b c ha hb hc, hs.mul_right c b c hc hb hc] at key
      have hd' : d = a * b * c * (tc * tc) := by
        apply mul_left_cancel₀ hc
        calc c * d = a * b * (tc * c) ^ 2 := hdisc
          _ = c * (a * b * c * (tc * tc)) := by ring
      rw [hd', hs.mul_sq_right hc (mul_ne_zero (mul_ne_zero ha hb) hc) htc0,
        hs.mul_right c (a * b) c hc (mul_ne_zero ha hb) hc, hs.mul_right c a b hc ha hb,
        hs.symm c a hc ha]
      have hP := hs.sq_eq_one a c ha hc
      have hQ := hs.sq_eq_one c b hc hb
      have hR := hs.sq_eq_one c c hc hc
      linear_combination (h a c * h c b * h c c) * key
        - h a b * (h c b) ^ 2 * (h c c) ^ 2 * hP - h a b * (h c c) ^ 2 * hQ - h a b * hR

end IsSymbol

/-- The constant `1` is a symbol on every field. With it, the statements on the Hasse
invariant become statements on the product of the lengths alone. -/
theorem one_isSymbol (F : Type*) [Field F] : IsSymbol (fun _ _ : F => (1 : ℤ)) where
  sq_eq_one := by intros; rfl
  symm := by intros; rfl
  mul_right := by intros; rfl
  self_neg := by intros; rfl
  one_sub := by intros; rfl

/-! ## The Hasse invariant of a list -/

/-- The Hasse invariant of a list of lengths: the product of `h aᵢ aⱼ` over `i < j`. -/
def hasse (h : F → F → ℤ) : List F → ℤ
  | [] => 1
  | a :: l => h a l.prod * hasse h l

theorem prod_ne_zero' {l : List F} (hl : ∀ a ∈ l, a ≠ 0) : l.prod ≠ 0 :=
  List.prod_ne_zero (fun h0 => hl 0 h0 rfl)

variable {h : F → F → ℤ}

theorem hasse_sq (hs : IsSymbol h) : ∀ l : List F, (∀ a ∈ l, a ≠ 0) → hasse h l * hasse h l = 1
  | [], _ => by simp [hasse]
  | a :: l, hl => by
      have ha : a ≠ 0 := hl a (by simp)
      have hl' : ∀ b ∈ l, b ≠ 0 := fun b hb => hl b (by simp [hb])
      have h1 := hs.sq_eq_one a l.prod ha (prod_ne_zero' hl')
      have h2 := hasse_sq hs l hl'
      simp only [hasse]
      calc h a l.prod * hasse h l * (h a l.prod * hasse h l)
          = (h a l.prod * h a l.prod) * (hasse h l * hasse h l) := by ring
        _ = 1 := by rw [h1, h2, mul_one]

/-- The Hasse invariant does not depend on the order of the lengths. -/
theorem hasse_perm (hs : IsSymbol h) {l₁ l₂ : List F} (p : l₁.Perm l₂) :
    (∀ a ∈ l₁, a ≠ 0) → hasse h l₁ = hasse h l₂ := by
  induction p with
  | nil => intro _; rfl
  | cons a p ih =>
      intro hl
      simp only [hasse]
      rw [p.prod_eq, ih (fun b hb => hl b (by simp [hb]))]
  | swap a b l =>
      intro hl
      have ha : a ≠ 0 := hl a (by simp)
      have hb : b ≠ 0 := hl b (by simp)
      have hP : l.prod ≠ 0 := prod_ne_zero' (fun c hc => hl c (by simp [hc]))
      simp only [hasse, List.prod_cons]
      rw [hs.mul_right b a l.prod hb ha hP, hs.mul_right a b l.prod ha hb hP, hs.symm b a hb ha]
      ring
  | trans p₁ _ ih₁ ih₂ =>
      intro hl
      rw [ih₁ hl]
      exact ih₂ (fun a ha => hl a (p₁.mem_iff.mpr ha))

/-- Replacing the tail of a list by one with the same Hasse invariant and the same product
up to a square does not change the Hasse invariant. -/
theorem hasse_cons_congr (hs : IsSymbol h) {a : F} (ha : a ≠ 0) {l l' : List F}
    (hl' : l'.prod ≠ 0) {s : F} (hs0 : s ≠ 0) (hp : l.prod = l'.prod * (s * s))
    (hh : hasse h l = hasse h l') : hasse h (a :: l) = hasse h (a :: l') := by
  simp only [hasse]
  rw [hp, hs.mul_sq_right ha hl' hs0, hh]

theorem hasse_append (hs : IsSymbol h) : ∀ (l₁ l₂ : List F), (∀ a ∈ l₁, a ≠ 0) →
    (∀ a ∈ l₂, a ≠ 0) → hasse h (l₁ ++ l₂) = hasse h l₁ * hasse h l₂ * h l₁.prod l₂.prod
  | [], l₂, _, h₂ => by
      simp only [List.nil_append, hasse, List.prod_nil, one_mul]
      rw [hs.left_one (prod_ne_zero' h₂), mul_one]
  | a :: l₁, l₂, h₁, h₂ => by
      have ha : a ≠ 0 := h₁ a (by simp)
      have h₁' : ∀ b ∈ l₁, b ≠ 0 := fun b hb => h₁ b (by simp [hb])
      have hP₁ := prod_ne_zero' h₁'
      have hP₂ := prod_ne_zero' h₂
      simp only [List.cons_append, hasse, List.prod_append, List.prod_cons]
      rw [hasse_append hs l₁ l₂ h₁' h₂, hs.mul_right a _ _ ha hP₁ hP₂, hs.mul_left ha hP₁ hP₂]
      ring

theorem triangle_succ (k : ℕ) : (k + 1) * (k + 1 - 1) / 2 = k + k * (k - 1) / 2 := by
  have e : (k + 1) * (k + 1 - 1) = 2 * k + k * (k - 1) := by
    cases k with
    | zero => rfl
    | succ j =>
        simp only [Nat.add_sub_cancel]
        ring
  rw [e, Nat.mul_add_div (by decide)]

/-- The Hasse invariant of `k` equal lengths `S`. -/
theorem hasse_replicate (hs : IsSymbol h) {S : F} (hS : S ≠ 0) :
    ∀ k : ℕ, hasse h (List.replicate k S) = h S (-1) ^ (k * (k - 1) / 2)
  | 0 => by simp [hasse]
  | k + 1 => by
      rw [List.replicate_succ]
      simp only [hasse, List.prod_replicate]
      rw [hasse_replicate hs hS k, hs.pow_right hS hS k, hs.self_eq_neg_one hS, triangle_succ,
        pow_add]

theorem hasse_replicate_one (hs : IsSymbol h) (k : ℕ) :
    hasse h (List.replicate k (1 : F)) = 1 := by
  rw [hasse_replicate hs one_ne_zero k, hs.left_one (neg_ne_zero.mpr one_ne_zero), one_pow]

end OLHHasse
