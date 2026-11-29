import OLH_upper

/-!
# An arithmetic law for run sizes divisible by 4

If `4 ∣ n` and an orthogonal Latin hypercube with `n` runs and `n - 2` columns exists, then
`x² + y² = 3 (n² - 1) z²` has an integer solution with `z ≠ 0`.

The proof follows the pattern of the Bruck–Ryser–Chowla theorem.
* The `n - 2` columns and the all-ones vector are `n - 1` mutually orthogonal vectors in `ℤⁿ`;
  the columns have squared length `S`, the all-ones vector has squared length `n`.
* Writing `S` as a sum of four squares turns each group of four columns into four orthogonal
  vectors of squared length `S²` (`gram_o`).
* A vector of squared length `μ²` can be reflected onto a coordinate axis, which removes one
  dimension and keeps all inner products up to a square factor (`peel`, `cancel`).
* After removing `n - 4` dimensions, three mutually orthogonal vectors of squared lengths
  `ν² S, ν² S, ν² n` remain in `ℤ⁴`; quaternion multiplication turns them into the two squares
  (`final4`).

Everything is over the integers; square factors are carried along instead of dividing.
-/

namespace OLH

/-! ## Inner products of integer sequences -/

/-- Inner product of the first `d` coordinates of two integer sequences. -/
def dotN : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | d + 1, f, g => dotN d f g + f d * g d

theorem dotN_comm (d : Nat) (f g : Nat → Int) : dotN d f g = dotN d g f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [dotN, ih, Int.mul_comm]

theorem dotN_lin (d : Nat) (a b : Int) (f g h : Nat → Int) :
    dotN d (fun i => a * f i + b * g i) h = a * dotN d f h + b * dotN d g h := by
  induction d with
  | zero => simp [dotN]
  | succ d ih => simp only [dotN, ih]; grind

theorem dotN_lin2 (d : Nat) (a b a' b' : Int) (f g f' g' : Nat → Int) :
    dotN d (fun i => a * f i + b * g i) (fun i => a' * f' i + b' * g' i)
      = a * a' * dotN d f f' + a * b' * dotN d f g' + b * a' * dotN d g f' + b * b' * dotN d g g' := by
  induction d with
  | zero => simp [dotN]
  | succ d ih => simp only [dotN, ih]; grind

theorem dotN_lin4 (d : Nat) (a0 a1 a2 a3 : Int) (f0 f1 f2 f3 h : Nat → Int) :
    dotN d (fun i => a0 * f0 i + a1 * f1 i + a2 * f2 i + a3 * f3 i) h
      = a0 * dotN d f0 h + a1 * dotN d f1 h + a2 * dotN d f2 h + a3 * dotN d f3 h := by
  induction d with
  | zero => simp [dotN]
  | succ d ih => simp only [dotN, ih]; grind

theorem dotN_shift (d : Nat) (f g : Nat → Int) :
    dotN (d + 1) f g = f 0 * g 0 + dotN d (fun i => f (i + 1)) (fun i => g (i + 1)) := by
  induction d with
  | zero => simp [dotN]
  | succ d ih =>
    have e : dotN (d + 1 + 1) f g = dotN (d + 1) f g + f (d + 1) * g (d + 1) := rfl
    rw [e, ih]
    simp only [dotN]
    omega

theorem dotN_one (d : Nat) : dotN d (fun _ => 1) (fun _ => 1) = (d : Int) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [dotN, ih]; omega

/-- The list inner product is `dotN` of the coordinate functions. -/
theorem dot_eq_dotN : ∀ (x y : List Int), x.length = y.length →
    dot x y = dotN x.length (fun i => x.getD i 0) (fun i => y.getD i 0)
  | [], y, _ => by simp [dot_nil_left, dotN]
  | a :: x, [], h => by simp at h
  | a :: x, b :: y, h => by
    have h' : x.length = y.length := by simpa using h
    have e : (a :: x).length = x.length + 1 := rfl
    rw [e, dotN_shift]
    simp only [dot, List.getD_cons_zero, List.getD_cons_succ]
    rw [dot_eq_dotN x y h']

theorem lsum_eq_dotN : ∀ (x : List Int),
    lsum x = dotN x.length (fun _ => 1) (fun i => x.getD i 0)
  | [] => by simp [lsum, dotN]
  | a :: x => by
    have e : (a :: x).length = x.length + 1 := rfl
    rw [e, dotN_shift]
    simp only [lsum, List.getD_cons_zero, List.getD_cons_succ]
    rw [lsum_eq_dotN x]
    omega

/-! ## Removing one dimension by a reflection -/

theorem peel_alg (μ od σ F fd gd Dof Dog A : Int) (hσ : σ = 1 ∨ σ = -1)
    (hA : A + od * od = μ * μ) (hf : Dof + od * fd = 0) (hg : Dog + od * gd = 0) :
    (2 * μ * (μ - σ * od)) * (2 * μ * (μ - σ * od)) * F
      + (2 * μ * (μ - σ * od)) * (2 * σ * μ * gd) * Dof
      + (2 * σ * μ * fd) * (2 * μ * (μ - σ * od)) * Dog
      + (2 * σ * μ * fd) * (2 * σ * μ * gd) * A
      = (2 * μ * (μ - σ * od)) * (2 * μ * (μ - σ * od)) * (F + fd * gd) := by
  have e1 : Dof = -(od * fd) := by omega
  have e2 : Dog = -(od * gd) := by omega
  have e3 : A = μ * μ - od * od := by omega
  subst e1 e2 e3
  rcases hσ with h | h <;> subst h <;> grind

/-- **One reflection.** If `o` has squared length `μ²` in dimension `d + 1`, there is a map into
dimension `d` that multiplies all inner products of vectors orthogonal to `o` by a non-zero square. -/
theorem peel (d : Nat) (o : Nat → Int) (μ : Int) (hμ : μ ≠ 0)
    (ho : dotN (d + 1) o o = μ * μ) :
    ∃ (T : (Nat → Int) → (Nat → Int)) (ν : Int), ν ≠ 0 ∧
      ∀ f g, dotN (d + 1) o f = 0 → dotN (d + 1) o g = 0 →
        dotN d (T f) (T g) = ν * ν * dotN (d + 1) f g := by
  have hσ : ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧ μ - σ * o d ≠ 0 := by
    by_cases h : o d = μ
    · exact ⟨-1, Or.inr rfl, by omega⟩
    · exact ⟨1, Or.inl rfl, by omega⟩
  obtain ⟨σ, hσ1, hσ2⟩ := hσ
  refine ⟨fun f => fun i => (2 * μ * (μ - σ * o d)) * f i + (2 * σ * μ * f d) * o i,
    2 * μ * (μ - σ * o d), ?_, ?_⟩
  · exact Int.mul_ne_zero (Int.mul_ne_zero (by omega) hμ) hσ2
  · intro f g hf hg
    rw [dotN_lin2]
    have ho' : dotN d o o + o d * o d = μ * μ := ho
    have hf' : dotN d o f + o d * f d = 0 := hf
    have hg' : dotN d o g + o d * g d = 0 := hg
    have e : dotN (d + 1) f g = dotN d f g + f d * g d := rfl
    rw [e, dotN_comm d f o]
    exact peel_alg μ (o d) σ (dotN d f g) (f d) (g d) (dotN d o f) (dotN d o g) (dotN d o o)
      hσ1 ho' hf' hg'

/-- **Cancellation.** `r` mutually orthogonal vectors of squared length `μ²` in dimension `d + r`
can be removed: there is a map into dimension `d` that multiplies all inner products of vectors
orthogonal to them by a non-zero square. -/
theorem cancel : ∀ (r d : Nat) (o : Nat → Nat → Int) (μ : Int), μ ≠ 0 →
    (∀ i, i < r → ∀ j, j < r → dotN (d + r) (o i) (o j) = if i = j then μ * μ else 0) →
    ∃ (T : (Nat → Int) → (Nat → Int)) (ν : Int), ν ≠ 0 ∧
      ∀ f g, (∀ i, i < r → dotN (d + r) (o i) f = 0) → (∀ i, i < r → dotN (d + r) (o i) g = 0) →
        dotN d (T f) (T g) = ν * ν * dotN (d + r) f g
  | 0, d, o, μ, _, _ => ⟨fun f => f, 1, by decide, by intro f g _ _; simp⟩
  | r + 1, d, o, μ, hμ, ho => by
    have hrr : dotN (d + r + 1) (o r) (o r) = μ * μ := by
      have := ho r (by omega) r (by omega)
      rw [if_pos rfl] at this
      exact this
    obtain ⟨T1, ν1, hν1, h1⟩ := peel (d + r) (o r) μ hμ hrr
    have orth : ∀ i, i < r → dotN (d + r + 1) (o r) (o i) = 0 := by
      intro i hi
      have := ho r (by omega) i (by omega)
      have hne : r ≠ i := by omega
      rw [if_neg hne] at this
      exact this
    have ho' : ∀ i, i < r → ∀ j, j < r →
        dotN (d + r) (T1 (o i)) (T1 (o j)) = if i = j then (ν1 * μ) * (ν1 * μ) else 0 := by
      intro i hi j hj
      rw [h1 _ _ (orth i hi) (orth j hj)]
      have := ho i (by omega) j (by omega)
      have e : d + (r + 1) = d + r + 1 := rfl
      rw [e] at this
      rw [this]
      by_cases hij : i = j
      · simp only [hij, if_true]; grind
      · simp [hij]
    obtain ⟨T2, ν2, hν2, h2⟩ := cancel r d (fun i => T1 (o i)) (ν1 * μ) (Int.mul_ne_zero hν1 hμ) ho'
    refine ⟨fun f => T2 (T1 f), ν2 * ν1, Int.mul_ne_zero hν2 hν1, ?_⟩
    intro f g hf hg
    have hfr : dotN (d + r + 1) (o r) f = 0 := hf r (by omega)
    have hgr : dotN (d + r + 1) (o r) g = 0 := hg r (by omega)
    have hf2 : ∀ i, i < r → dotN (d + r) (T1 (o i)) (T1 f) = 0 := by
      intro i hi
      rw [h1 _ _ (orth i hi) hfr]
      have := hf i (by omega)
      have e : d + (r + 1) = d + r + 1 := rfl
      rw [e] at this
      rw [this]; simp
    have hg2 : ∀ i, i < r → dotN (d + r) (T1 (o i)) (T1 g) = 0 := by
      intro i hi
      rw [h1 _ _ (orth i hi) hgr]
      have := hg i (by omega)
      have e : d + (r + 1) = d + r + 1 := rfl
      rw [e] at this
      rw [this]; simp
    rw [h2 _ _ hf2 hg2, h1 _ _ hfr hgr]
    have e : d + (r + 1) = d + r + 1 := rfl
    rw [e]
    grind

/-! ## The last step, in dimension 4 -/

/-- Polarised four-square identity: `(x·p)(y·p) + A(x)·A(y) = |p|² (x·y)`, where `A(x)` is the
imaginary part of the quaternion product `x p̄`. -/
theorem euler_polar (p0 p1 p2 p3 x0 x1 x2 x3 y0 y1 y2 y3 : Int) :
    (x0*p0 + x1*p1 + x2*p2 + x3*p3) * (y0*p0 + y1*p1 + y2*p2 + y3*p3)
    + (-(x0*p1) + x1*p0 - x2*p3 + x3*p2) * (-(y0*p1) + y1*p0 - y2*p3 + y3*p2)
    + (-(x0*p2) + x1*p3 + x2*p0 - x3*p1) * (-(y0*p2) + y1*p3 + y2*p0 - y3*p1)
    + (-(x0*p3) - x1*p2 + x2*p1 + x3*p0) * (-(y0*p3) - y1*p2 + y2*p1 + y3*p0)
    = (p0*p0 + p1*p1 + p2*p2 + p3*p3) * (x0*y0 + x1*y1 + x2*y2 + x3*y3) := by grind

/-- In `ℤ³`: if `u` has squared length `ρ²` with `ρ ≠ 0` and `s` is orthogonal to `u`, then the
squared length of `s` is a sum of two rational squares. -/
theorem three_dim (u1 u2 u3 s1 s2 s3 ρ K : Int) (hρ : ρ ≠ 0)
    (huu : u1*u1 + u2*u2 + u3*u3 = ρ*ρ) (hus : u1*s1 + u2*s2 + u3*s3 = 0)
    (hss : s1*s1 + s2*s2 + s3*s3 = K) :
    ∃ x y z : Int, z ≠ 0 ∧ x*x + y*y = K * (z*z) := by
  by_cases hw : u1*u1 + u2*u2 = 0
  · have n1 := mul_self_nonneg' u1
    have n2 := mul_self_nonneg' u2
    have h1 : u1 = 0 := by
      have : u1 * u1 = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h | h <;> exact h
    have h2 : u2 = 0 := by
      have : u2 * u2 = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h | h <;> exact h
    subst h1 h2
    have h3 : u3 ≠ 0 := by
      intro h; subst h
      have : ρ * ρ = 0 := by simpa using huu.symm
      rcases Int.mul_eq_zero.mp this with h | h <;> exact hρ h
    have hs3 : s3 = 0 := by
      have : u3 * s3 = 0 := by simpa using hus
      rcases Int.mul_eq_zero.mp this with h | h
      · exact absurd h h3
      · exact h
    subst hs3
    exact ⟨s1, s2, 1, by decide, by rw [← hss]; simp⟩
  · refine ⟨(s1*u2 - s2*u1)*u1 - (s3*ρ)*u2, (s1*u2 - s2*u1)*u2 + (s3*ρ)*u1, u1*u1 + u2*u2, hw, ?_⟩
    have id1 : (s1*u2 - s2*u1)*(s1*u2 - s2*u1) + s3*s3*(u1*u1 + u2*u2 + u3*u3)
        = (s1*s1 + s2*s2 + s3*s3)*(u1*u1 + u2*u2) + (s3*u3 - s1*u1 - s2*u2) * (u1*s1 + u2*s2 + u3*s3) := by
      grind
    rw [huu, hus, hss] at id1
    have key : (s1*u2 - s2*u1)*(s1*u2 - s2*u1) + (s3*ρ)*(s3*ρ) = K * (u1*u1 + u2*u2) := by grind
    have br : ∀ α γ a b : Int,
        (α*a - γ*b)*(α*a - γ*b) + (α*b + γ*a)*(α*b + γ*a) = (α*α + γ*γ)*(a*a + b*b) := by
      intro α γ a b; grind
    rw [br, key]; grind

/-- Three mutually orthogonal vectors in `ℤ⁴` with squared lengths `ν² S, ν² S, ν² n` force
`n S` to be a sum of two rational squares. -/
theorem final4 (p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3 ν S n : Int) (hν : ν ≠ 0) (hS : S ≠ 0)
    (hpp : p0*p0 + p1*p1 + p2*p2 + p3*p3 = ν*ν*S)
    (hqq : q0*q0 + q1*q1 + q2*q2 + q3*q3 = ν*ν*S)
    (hrr : r0*r0 + r1*r1 + r2*r2 + r3*r3 = ν*ν*n)
    (hqp : q0*p0 + q1*p1 + q2*p2 + q3*p3 = 0)
    (hrp : r0*p0 + r1*p1 + r2*p2 + r3*p3 = 0)
    (hqr : q0*r0 + q1*r1 + q2*r2 + q3*r3 = 0) :
    ∃ x y z : Int, z ≠ 0 ∧ x*x + y*y = n * S * (z*z) := by
  have Eqq := euler_polar p0 p1 p2 p3 q0 q1 q2 q3 q0 q1 q2 q3
  have Eqr := euler_polar p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3
  have Err := euler_polar p0 p1 p2 p3 r0 r1 r2 r3 r0 r1 r2 r3
  rw [hqp, hpp, hqq] at Eqq
  rw [hqp, hrp, hpp, hqr] at Eqr
  rw [hrp, hpp, hrr] at Err
  have hρ : ν*ν*S ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero hν hν) hS
  obtain ⟨x, y, z, hz, hxy⟩ := three_dim _ _ _ _ _ _ (ν*ν*S) (ν*ν*S*(ν*ν*n)) hρ
    (by simpa using Eqq) (by simpa using Eqr) (by simpa using Err)
  refine ⟨x, y, ν*ν*z, Int.mul_ne_zero (Int.mul_ne_zero hν hν) hz, ?_⟩
  rw [hxy]; grind

/-! ## From a design to vectors -/

/-- Coordinate function of column `j`. -/
def cf (rows : List (List Int)) (j : Nat) : Nat → Int := fun i => (col rows j).getD i 0

theorem col_facts (n k : Nat) (rows : List (List Int)) (h : IsOLH n k rows) :
    (∀ i, i < k → ∀ j, j < k →
        dotN n (cf rows i) (cf rows j) = if i = j then dot (levels n) (levels n) else 0)
    ∧ (∀ j, j < k → dotN n (fun _ => 1) (cf rows j) = 0) := by
  obtain ⟨hlen, hrow, hperm, horth⟩ := h
  have hl : ∀ j, j < k → (col rows j).length = n := by
    intro j hj; rw [(hperm j hj).length_eq]; simp [levels]
  constructor
  · intro i hi j hj
    have := dot_eq_dotN (col rows i) (col rows j) (by rw [hl i hi, hl j hj])
    rw [hl i hi] at this
    unfold cf; rw [← this]
    by_cases hij : i = j
    · subst hij; simp only [if_true]; exact dot_self_perm (hperm i hi)
    · simp only [hij, if_false]; exact horth i hi j hj hij
  · intro j hj
    have := lsum_eq_dotN (col rows j)
    rw [hl j hj] at this
    unfold cf; rw [← this, lsum_perm (hperm j hj), lsum_levels]

/-- The matrix of left multiplication by the quaternion `h0 + h1 i + h2 j + h3 k`: its rows are
mutually orthogonal with squared length `h0² + h1² + h2² + h3²`. -/
def qm (h0 h1 h2 h3 : Int) : Nat → Nat → Int
  | 0, 0 => h0 | 0, 1 => h1 | 0, 2 => h2 | 0, _ => h3
  | 1, 0 => -h1 | 1, 1 => h0 | 1, 2 => h3 | 1, _ => -h2
  | 2, 0 => -h2 | 2, 1 => -h3 | 2, 2 => h0 | 2, _ => h1
  | _, 0 => -h3 | _, 1 => h2 | _, 2 => -h1 | _, _ => h0

/-- Vector `i` of the new family: columns `4⌊i/4⌋, …, 4⌊i/4⌋ + 3` combined with row `i mod 4` of `qm`. -/
def ofam (h0 h1 h2 h3 : Int) (c : Nat → Nat → Int) (i : Nat) : Nat → Int :=
  fun x => qm h0 h1 h2 h3 (i % 4) 0 * c (4 * (i / 4)) x + qm h0 h1 h2 h3 (i % 4) 1 * c (4 * (i / 4) + 1) x
    + qm h0 h1 h2 h3 (i % 4) 2 * c (4 * (i / 4) + 2) x + qm h0 h1 h2 h3 (i % 4) 3 * c (4 * (i / 4) + 3) x

theorem ofam_orth (m K : Nat) (h0 h1 h2 h3 : Int) (c : Nat → Nat → Int) (w : Nat → Int)
    (hw : ∀ i, i < K → dotN m (c i) w = 0) (i : Nat) (hi : 4 * (i / 4) + 3 < K) :
    dotN m (ofam h0 h1 h2 h3 c i) w = 0 := by
  unfold ofam
  rw [dotN_lin4, hw _ (by omega), hw _ (by omega), hw _ (by omega), hw _ (by omega)]; simp

/-- The new family is orthogonal with squared length `S²`. -/
theorem gram_o (m K : Nat) (h0 h1 h2 h3 S : Int) (hsq : h0*h0 + h1*h1 + h2*h2 + h3*h3 = S)
    (c : Nat → Nat → Int)
    (hc : ∀ i, i < K → ∀ j, j < K → dotN m (c i) (c j) = if i = j then S else 0)
    (i j : Nat) (hi : 4 * (i / 4) + 3 < K) (hj : 4 * (j / 4) + 3 < K) :
    dotN m (ofam h0 h1 h2 h3 c i) (ofam h0 h1 h2 h3 c j) = if i = j then S * S else 0 := by
  unfold ofam
  rw [dotN_lin4, dotN_comm m (c (4 * (i / 4))), dotN_comm m (c (4 * (i / 4) + 1)),
    dotN_comm m (c (4 * (i / 4) + 2)), dotN_comm m (c (4 * (i / 4) + 3))]
  simp only [dotN_lin4]
  by_cases hb : i / 4 = j / 4
  · -- same block
    have G00 : dotN m (c (4 * (j / 4))) (c (4 * (i / 4))) = S := by
      rw [hc _ (by omega) _ (by omega), if_pos (by omega)]
    have G01 : dotN m (c (4 * (j / 4))) (c (4 * (i / 4) + 1)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G02 : dotN m (c (4 * (j / 4))) (c (4 * (i / 4) + 2)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G03 : dotN m (c (4 * (j / 4))) (c (4 * (i / 4) + 3)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G10 : dotN m (c (4 * (j / 4) + 1)) (c (4 * (i / 4))) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G11 : dotN m (c (4 * (j / 4) + 1)) (c (4 * (i / 4) + 1)) = S := by
      rw [hc _ (by omega) _ (by omega), if_pos (by omega)]
    have G12 : dotN m (c (4 * (j / 4) + 1)) (c (4 * (i / 4) + 2)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G13 : dotN m (c (4 * (j / 4) + 1)) (c (4 * (i / 4) + 3)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G20 : dotN m (c (4 * (j / 4) + 2)) (c (4 * (i / 4))) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G21 : dotN m (c (4 * (j / 4) + 2)) (c (4 * (i / 4) + 1)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G22 : dotN m (c (4 * (j / 4) + 2)) (c (4 * (i / 4) + 2)) = S := by
      rw [hc _ (by omega) _ (by omega), if_pos (by omega)]
    have G23 : dotN m (c (4 * (j / 4) + 2)) (c (4 * (i / 4) + 3)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G30 : dotN m (c (4 * (j / 4) + 3)) (c (4 * (i / 4))) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G31 : dotN m (c (4 * (j / 4) + 3)) (c (4 * (i / 4) + 1)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G32 : dotN m (c (4 * (j / 4) + 3)) (c (4 * (i / 4) + 2)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G33 : dotN m (c (4 * (j / 4) + 3)) (c (4 * (i / 4) + 3)) = S := by
      rw [hc _ (by omega) _ (by omega), if_pos (by omega)]
    simp only [G00, G01, G02, G03, G10, G11, G12, G13, G20, G21, G22, G23, G30, G31, G32, G33]
    have hi4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    subst hsq
    rcases hi4 with e | e | e | e <;> rcases hj4 with e' | e' | e' | e' <;> rw [e, e'] <;>
      first
        | (rw [if_pos (by omega)]; simp only [qm]; grind)
        | (rw [if_neg (by omega)]; simp only [qm]; grind)
  · -- different blocks
    have G00 : dotN m (c (4 * (j / 4))) (c (4 * (i / 4))) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G01 : dotN m (c (4 * (j / 4))) (c (4 * (i / 4) + 1)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G02 : dotN m (c (4 * (j / 4))) (c (4 * (i / 4) + 2)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G03 : dotN m (c (4 * (j / 4))) (c (4 * (i / 4) + 3)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G10 : dotN m (c (4 * (j / 4) + 1)) (c (4 * (i / 4))) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G11 : dotN m (c (4 * (j / 4) + 1)) (c (4 * (i / 4) + 1)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G12 : dotN m (c (4 * (j / 4) + 1)) (c (4 * (i / 4) + 2)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G13 : dotN m (c (4 * (j / 4) + 1)) (c (4 * (i / 4) + 3)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G20 : dotN m (c (4 * (j / 4) + 2)) (c (4 * (i / 4))) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G21 : dotN m (c (4 * (j / 4) + 2)) (c (4 * (i / 4) + 1)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G22 : dotN m (c (4 * (j / 4) + 2)) (c (4 * (i / 4) + 2)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G23 : dotN m (c (4 * (j / 4) + 2)) (c (4 * (i / 4) + 3)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G30 : dotN m (c (4 * (j / 4) + 3)) (c (4 * (i / 4))) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G31 : dotN m (c (4 * (j / 4) + 3)) (c (4 * (i / 4) + 1)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G32 : dotN m (c (4 * (j / 4) + 3)) (c (4 * (i / 4) + 2)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    have G33 : dotN m (c (4 * (j / 4) + 3)) (c (4 * (i / 4) + 3)) = 0 := by
      rw [hc _ (by omega) _ (by omega), if_neg (by omega)]
    simp only [G00, G01, G02, G03, G10, G11, G12, G13, G20, G21, G22, G23, G30, G31, G32, G33]
    rw [if_neg (by omega)]; simp

theorem dotN4 (f g : Nat → Int) :
    dotN 4 f g = f 0 * g 0 + f 1 * g 1 + f 2 * g 2 + f 3 * g 3 := by
  simp [dotN]

/-! ## The law -/

/-- **Main theorem.** Let `4 ∣ n`, and let `S`, the squared length of a column, be written as a
sum of four squares. If a design with `n` runs and `n - 2` columns exists, then `n S` is a sum of
two rational squares. -/
theorem two_squares_nS (n : Nat) (hn : 0 < n) (h4 : n % 4 = 0)
    (h0 h1 h2 h3 : Int) (hsq : h0*h0 + h1*h1 + h2*h2 + h3*h3 = dot (levels n) (levels n))
    (rows : List (List Int)) (h : IsOLH n (n - 2) rows) :
    ∃ x y z : Int, z ≠ 0 ∧ x*x + y*y = (n : Int) * dot (levels n) (levels n) * (z*z) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 4 + 4 * t := ⟨n / 4 - 1, by omega⟩
  have hk : 4 + 4 * t - 2 = 4 * t + 2 := by omega
  rw [hk] at h
  have h3S := dot_levels (4 + 4 * t)
  have hN : (4 : Int) ≤ ((4 + 4 * t : Nat) : Int) := by omega
  generalize hS : dot (levels (4 + 4 * t)) (levels (4 + 4 * t)) = S at hsq h3S ⊢
  obtain ⟨hG, hone⟩ := col_facts _ _ rows h
  rw [hS] at hG
  have hSne : S ≠ 0 := by
    intro hz
    rw [hz] at h3S
    generalize ((4 + 4 * t : Nat) : Int) = N at h3S hN
    have h16 : (4 : Int) * 4 ≤ N * N := Int.mul_le_mul hN hN (by omega) (by omega)
    have : N * (N * N - 1) = 0 := by omega
    rcases Int.mul_eq_zero.mp this with h | h <;> omega
  have ho : ∀ i, i < 4 * t → ∀ j, j < 4 * t →
      dotN (4 + 4 * t) (ofam h0 h1 h2 h3 (cf rows) i) (ofam h0 h1 h2 h3 (cf rows) j)
        = if i = j then S * S else 0 :=
    fun i hi j hj => gram_o (4 + 4 * t) (4 * t + 2) h0 h1 h2 h3 S hsq (cf rows) hG i j (by omega) (by omega)
  obtain ⟨T, ν, hν, hT⟩ := cancel (4 * t) 4 (ofam h0 h1 h2 h3 (cf rows)) S hSne ho
  -- the three remaining vectors: the last two columns and the all-ones vector
  have o1 : ∀ i, i < 4 * t → dotN (4 + 4 * t) (ofam h0 h1 h2 h3 (cf rows) i) (cf rows (4 * t)) = 0 :=
    fun i hi => ofam_orth (4 + 4 * t) (4 * t) h0 h1 h2 h3 (cf rows) _
      (fun a ha => by rw [hG a (by omega) (4 * t) (by omega), if_neg (by omega)]) i (by omega)
  have o2 : ∀ i, i < 4 * t → dotN (4 + 4 * t) (ofam h0 h1 h2 h3 (cf rows) i) (cf rows (4 * t + 1)) = 0 :=
    fun i hi => ofam_orth (4 + 4 * t) (4 * t) h0 h1 h2 h3 (cf rows) _
      (fun a ha => by rw [hG a (by omega) (4 * t + 1) (by omega), if_neg (by omega)]) i (by omega)
  have o3 : ∀ i, i < 4 * t → dotN (4 + 4 * t) (ofam h0 h1 h2 h3 (cf rows) i) (fun _ => 1) = 0 :=
    fun i hi => ofam_orth (4 + 4 * t) (4 * t) h0 h1 h2 h3 (cf rows) _
      (fun a ha => by rw [dotN_comm]; exact hone a (by omega)) i (by omega)
  have hPP := hT _ _ o1 o1
  have hQQ := hT _ _ o2 o2
  have hRR := hT _ _ o3 o3
  have hQP := hT _ _ o2 o1
  have hRP := hT _ _ o3 o1
  have hQR := hT _ _ o2 o3
  rw [hG _ (by omega) _ (by omega), if_pos rfl] at hPP hQQ
  rw [dotN_one] at hRR
  rw [hG _ (by omega) _ (by omega), if_neg (by omega)] at hQP
  rw [hone _ (by omega)] at hRP
  rw [dotN_comm (4 + 4 * t), hone _ (by omega)] at hQR
  rw [dotN4] at hPP hQQ hRR hQP hRP hQR
  exact final4 _ _ _ _ _ _ _ _ _ _ _ _ ν S _ hν hSne hPP hQQ hRR
    (by simpa using hQP) (by simpa using hRP) (by simpa using hQR)

/-- **The law, in its usual form.** Under the same hypotheses, `x² + y² = 3 (n² - 1) z²` has an
integer solution with `z ≠ 0`. -/
theorem two_squares_law (n : Nat) (hn : 0 < n) (h4 : n % 4 = 0)
    (h0 h1 h2 h3 : Int) (hsq : h0*h0 + h1*h1 + h2*h2 + h3*h3 = dot (levels n) (levels n))
    (rows : List (List Int)) (h : IsOLH n (n - 2) rows) :
    ∃ x y z : Int, z ≠ 0 ∧ x*x + y*y = 3 * ((n : Int) * n - 1) * (z*z) := by
  obtain ⟨x, y, z, hz, hxy⟩ := two_squares_nS n hn h4 h0 h1 h2 h3 hsq rows h
  have e3 := dot_levels n
  refine ⟨3 * x, 3 * y, (n : Int) * z, Int.mul_ne_zero (by omega) hz, ?_⟩
  generalize dot (levels n) (levels n) = S at hxy e3
  grind

#print axioms cancel
#print axioms two_squares_nS
#print axioms two_squares_law

end OLH
