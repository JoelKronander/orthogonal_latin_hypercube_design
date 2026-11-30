import OLH_upper
/-!
# Sums, characters of `F_2^n`, and the inner product of two weighted sums of characters

* `allBits n`: all bit vectors of length `n` (the runs of the design).
* `chi y x = (-1)^<y,x>`.
* `chi_sum`: `Σ_x chi y x * chi y' x = 2^n` if `y = y'`, and `0` otherwise.
* `ipG R A B = Σ_{a ∈ A} Σ_{b ∈ B} [R a.key b.key] a.weight * b.weight` for weighted lists.
* `dot_colval`: the inner product of two columns `x ↦ Σ w chi y x` is `2^n` times `ipG (=)`.

Core Lean 4 only.
-/
namespace OLH

theorem dot_comm : ∀ (a b : List Int), dot a b = dot b a
  | [], b => by rw [dot_nil_left, dot_nil_right]
  | _ :: _, [] => by rw [dot_nil_left, dot_nil_right]
  | x :: a, y :: b => by simp only [dot]; rw [dot_comm a b, Int.mul_comm]

theorem lsum_map_zero {α : Type} (l : List α) : lsum (l.map (fun _ => (0 : Int))) = 0 := by
  rw [lsum_map_const]; simp

theorem lsum_map_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    lsum (l.map (fun s => f s * c)) = lsum (l.map f) * c := by
  rw [lsum_map_congr l _ (fun s => c * f s) (fun s _ => Int.mul_comm _ _), lsum_map_mul_left,
    Int.mul_comm]

/-- Interchanging two finite sums. -/
theorem lsum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (F : α → β → Int) :
    lsum (l₁.map (fun a => lsum (l₂.map (fun b => F a b))))
      = lsum (l₂.map (fun b => lsum (l₁.map (fun a => F a b)))) := by
  induction l₁ with
  | nil => simp only [List.map_nil, lsum]; rw [lsum_map_zero]
  | cons a l ih =>
    simp only [List.map_cons, lsum]
    rw [ih, ← lsum_map_add]

/-- A product of two sums is a double sum. -/
theorem lsum_mul_lsum {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → Int) (g : β → Int) :
    lsum (l₁.map f) * lsum (l₂.map g)
      = lsum (l₁.map (fun a => lsum (l₂.map (fun b => f a * g b)))) := by
  rw [← lsum_map_mul_right]
  exact lsum_map_congr l₁ _ _ (fun a _ => (lsum_map_mul_left l₂ (f a) g).symm)

/-! ## Bit vectors and characters -/

/-- Inner product mod 2 of two bit vectors. -/
def bdot : List Bool → List Bool → Bool
  | a :: as, b :: bs => xor (a && b) (bdot as bs)
  | _, _ => false

/-- The contrast (character) `x ↦ (-1)^<y,x>`. -/
def chi (y x : List Bool) : Int := if bdot y x then -1 else 1

/-- All bit vectors of length `n`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).map (fun x => false :: x) ++ (allBits n).map (fun x => true :: x)

theorem length_allBits : ∀ n : Nat, (allBits n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allBits, List.length_append, List.length_map, length_allBits n]
      rw [Nat.pow_succ]; omega

theorem mem_allBits : ∀ (n : Nat) (x : List Bool), x ∈ allBits n ↔ x.length = n
  | 0, x => by cases x <;> simp [allBits]
  | n + 1, x => by
      simp only [allBits, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;>
          simp [(mem_allBits n y).mp hy]
      · intro h
        cases x with
        | nil => simp at h
        | cons b y =>
          have hy : y ∈ allBits n := (mem_allBits n y).mpr (by simpa using h)
          cases b
          · exact Or.inl ⟨y, hy, rfl⟩
          · exact Or.inr ⟨y, hy, rfl⟩

theorem chi_cons_false (a : Bool) (y x : List Bool) : chi (a :: y) (false :: x) = chi y x := by
  simp [chi, bdot]

theorem chi_cons_true (a : Bool) (y x : List Bool) :
    chi (a :: y) (true :: x) = (if a then -1 else 1) * chi y x := by
  cases a <;> simp [chi, bdot] <;> cases bdot y x <;> simp

/-- Orthogonality of characters. -/
theorem chi_sum : ∀ (n : Nat) (y y' : List Bool), y.length = n → y'.length = n →
    lsum ((allBits n).map (fun x => chi y x * chi y' x)) = if y = y' then (2 : Int) ^ n else 0
  | 0, y, y', h, h' => by
      cases y with
      | cons _ _ => simp at h
      | nil =>
        cases y' with
        | cons _ _ => simp at h'
        | nil => simp [allBits, lsum, chi, bdot]
  | n + 1, y, y', h, h' => by
      cases y with
      | nil => simp at h
      | cons a y =>
        cases y' with
        | nil => simp at h'
        | cons a' y' =>
          have ih := chi_sum n y y' (by simpa using h) (by simpa using h')
          simp only [allBits, List.map_append, List.map_map, lsum_append]
          have e1 : lsum ((allBits n).map ((fun x => chi (a :: y) x * chi (a' :: y') x) ∘
              (fun x => false :: x))) = lsum ((allBits n).map (fun x => chi y x * chi y' x)) :=
            lsum_map_congr _ _ _ (fun x _ => by simp [chi_cons_false])
          have e2 : lsum ((allBits n).map ((fun x => chi (a :: y) x * chi (a' :: y') x) ∘
              (fun x => true :: x)))
              = ((if a then -1 else 1) * (if a' then -1 else 1))
                * lsum ((allBits n).map (fun x => chi y x * chi y' x)) := by
            rw [← lsum_map_mul_left]
            exact lsum_map_congr _ _ _ (fun x _ => by
              simp only [Function.comp, chi_cons_true]
              generalize chi y x = u; generalize chi y' x = w
              cases a <;> cases a' <;> simp <;> grind)
          rw [e1, e2, ih, Int.pow_succ]
          by_cases hy : y = y'
          · subst hy
            cases a <;> cases a' <;> simp <;> omega
          · have : ¬ (a :: y = a' :: y') := by
              intro hc; exact hy (List.cons.inj hc).2
            simp [hy, this]

/-! ## Weighted lists and the bilinear form `ipG` -/

/-- `Σ_{a ∈ A} Σ_{b ∈ B} [R a.2 b.2] a.1 * b.1`. -/
def ipG {α β : Type} (R : α → β → Bool) (A : List (Int × α)) (B : List (Int × β)) : Int :=
  lsum (A.map (fun a => lsum (B.map (fun b => if R a.2 b.2 then a.1 * b.1 else 0))))

theorem ipG_append_left {α β : Type} (R : α → β → Bool) (A A' : List (Int × α))
    (B : List (Int × β)) : ipG R (A ++ A') B = ipG R A B + ipG R A' B := by
  simp only [ipG, List.map_append, lsum_append]

theorem ipG_append_right {α β : Type} (R : α → β → Bool) (A : List (Int × α))
    (B B' : List (Int × β)) : ipG R A (B ++ B') = ipG R A B + ipG R A B' := by
  simp only [ipG, List.map_append, lsum_append]
  rw [lsum_map_add]

theorem ipG_congr {α β : Type} (R R' : α → β → Bool) (A : List (Int × α)) (B : List (Int × β))
    (h : ∀ a ∈ A, ∀ b ∈ B, R a.2 b.2 = R' a.2 b.2) : ipG R A B = ipG R' A B := by
  unfold ipG
  exact lsum_map_congr A _ _ (fun a ha => lsum_map_congr B _ _ (fun b hb => by rw [h a ha b hb]))

theorem ipG_false {α β : Type} (A : List (Int × α)) (B : List (Int × β)) :
    ipG (fun _ _ => false) A B = 0 := by
  unfold ipG
  rw [lsum_map_congr A _ (fun _ => 0) (fun a _ => by simp [lsum_map_zero]), lsum_map_zero]

/-- Transposition. -/
theorem ipG_swap {α β : Type} (R : α → β → Bool) (A : List (Int × α)) (B : List (Int × β)) :
    ipG R A B = ipG (fun y x => R x y) B A := by
  unfold ipG
  rw [lsum_comm]
  exact lsum_map_congr B _ _ (fun b _ => lsum_map_congr A _ _ (fun a _ => by
    rw [Int.mul_comm]))

theorem ipG_key_left {α β γ : Type} (R : α → β → Bool) (g : γ → α) (A : List (Int × γ))
    (B : List (Int × β)) :
    ipG R (A.map (fun a => (a.1, g a.2))) B = ipG (fun x y => R (g x) y) A B := by
  simp only [ipG, List.map_map]; rfl

theorem ipG_key_right {α β γ : Type} (R : α → β → Bool) (g : γ → β) (A : List (Int × α))
    (B : List (Int × γ)) :
    ipG R A (B.map (fun b => (b.1, g b.2))) = ipG (fun x y => R x (g y)) A B := by
  simp only [ipG, List.map_map]; rfl

theorem ipG_scale_left {α β : Type} (R : α → β → Bool) (c : Int) (A : List (Int × α))
    (B : List (Int × β)) :
    ipG R (A.map (fun a => (c * a.1, a.2))) B = c * ipG R A B := by
  simp only [ipG, List.map_map]
  rw [← lsum_map_mul_left]
  refine lsum_map_congr A _ _ (fun a _ => ?_)
  rw [← lsum_map_mul_left]
  refine lsum_map_congr B _ _ (fun b _ => ?_)
  split
  · rw [Int.mul_assoc]
  · simp

theorem ipG_scale_right {α β : Type} (R : α → β → Bool) (c : Int) (A : List (Int × α))
    (B : List (Int × β)) :
    ipG R A (B.map (fun b => (c * b.1, b.2))) = c * ipG R A B := by
  rw [ipG_swap, ipG_scale_left, ← ipG_swap]

/-- If `R` is the disjoint union of `R₁` and `R₂` on the keys that occur, `ipG` adds. -/
theorem ipG_or {α β : Type} (R R₁ R₂ : α → β → Bool) (A : List (Int × α)) (B : List (Int × β))
    (h : ∀ a ∈ A, ∀ b ∈ B, (R a.2 b.2 = true ↔ (R₁ a.2 b.2 = true ∨ R₂ a.2 b.2 = true))
      ∧ ¬ (R₁ a.2 b.2 = true ∧ R₂ a.2 b.2 = true)) :
    ipG R A B = ipG R₁ A B + ipG R₂ A B := by
  unfold ipG
  rw [← lsum_map_add]
  refine lsum_map_congr A _ _ (fun a ha => ?_)
  rw [← lsum_map_add]
  refine lsum_map_congr B _ _ (fun b hb => ?_)
  have := h a ha b hb
  cases h0 : R a.2 b.2 <;> cases h1 : R₁ a.2 b.2 <;> cases h2 : R₂ a.2 b.2 <;> simp_all

/-! ## Columns as weighted sums of characters -/

/-- The value at the run `x` of the column given by the weighted list `s` of functionals. -/
def colval (s : List (Int × List Bool)) (x : List Bool) : Int :=
  lsum (s.map (fun a => a.1 * chi a.2 x))

/-- Equality of functionals, as a Boolean relation. -/
def eqB (y y' : List Bool) : Bool := decide (y = y')

/-- The inner product of two columns is `2^n` times the sum of the products of the weights over
the common functionals. -/
theorem dot_colval (n : Nat) (s s' : List (Int × List Bool))
    (hs : ∀ a ∈ s, a.2.length = n) (hs' : ∀ b ∈ s', b.2.length = n) :
    dot ((allBits n).map (colval s)) ((allBits n).map (colval s')) = (2 : Int) ^ n * ipG eqB s s' := by
  rw [dot_map]
  unfold colval
  rw [lsum_map_congr (allBits n) _ _ (fun x _ => lsum_mul_lsum s s' _ _), lsum_comm]
  unfold ipG
  rw [← lsum_map_mul_left]
  refine lsum_map_congr s _ _ (fun a ha => ?_)
  rw [lsum_comm, ← lsum_map_mul_left]
  refine lsum_map_congr s' _ _ (fun b hb => ?_)
  have e : lsum ((allBits n).map (fun x => a.1 * chi a.2 x * (b.1 * chi b.2 x)))
      = (a.1 * b.1) * lsum ((allBits n).map (fun x => chi a.2 x * chi b.2 x)) := by
    rw [← lsum_map_mul_left]
    exact lsum_map_congr _ _ _ (fun x _ => by grind)
  rw [e, chi_sum n a.2 b.2 (hs a ha) (hs' b hb)]
  unfold eqB
  by_cases h : a.2 = b.2
  · simp [h, Int.mul_comm]
  · simp [h]

end OLH
