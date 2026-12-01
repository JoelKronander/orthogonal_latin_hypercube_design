import Theorem4.OrthogonalArray

/-!
# Lemma 3: cubes of primes

* `oa3_isOLH`: an orthogonal array of strength three with `s^3` rows, `k` columns and `s` symbols gives an
  orthogonal Latin hypercube with `s^3` runs and `k / 3` columns (three columns of the array, read as the
  three digits of a number in base `s`, give one column of the design).
* `vdm_oa3`: for a prime `q`, the rows `(x₀ + t x₁ + t² x₂ mod q)`, `t = 0, …, q - 1`, form such an array
  with `q` columns.
* `exists_cube`: hence a design with `q^3` runs and `q / 3` columns for every prime `q`.

Core Lean only.
-/

namespace OLH

/-! ## An injective map of `0, …, N - 1` into itself is a rearrangement -/

theorem sumTo_const (n : Nat) (a : Int) : sumTo n (fun _ => a) = (n : Int) * a := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [ih]; push_cast; grind

theorem sumTo_indicator (N a : Nat) (ha : a < N) :
    sumTo N (fun v => if a = v then (1 : Int) else 0) = 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sumTo]
    by_cases h : a = N
    · subst h
      rw [sumTo_congr (g := fun _ => 0) (fun v hv => by
        have : ¬ a = v := by omega
        simp [this]), sumTo_zero]
      simp
    · rw [ih (by omega)]
      simp [h]

theorem sumTo_count (N : Nat) : ∀ l : List Nat, (∀ x ∈ l, x < N) →
    sumTo N (fun v => (l.count v : Int)) = (l.length : Int)
  | [], _ => by simp [sumTo_zero]
  | a :: l, h => by
      have ih := sumTo_count N l (fun x hx => h x (by simp [hx]))
      have e : ∀ v, v < N → ((a :: l).count v : Int)
          = 1 * (l.count v : Int) + 1 * (if a = v then (1 : Int) else 0) := by
        intro v _
        rw [List.count_cons]
        by_cases hav : a = v <;> simp [hav]
      rw [sumTo_congr e, sumTo_lin, ih, sumTo_indicator N a (h a (by simp))]
      simp

theorem sumTo_le_of_le_one (N : Nat) (f : Nat → Int) (h : ∀ v, v < N → f v ≤ 1) : sumTo N f ≤ (N : Int) := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih =>
    simp only [sumTo]
    have h1 := ih (fun v hv => h v (by omega))
    have h2 := h N (by omega)
    omega

theorem all_one_of_sum (N : Nat) (f : Nat → Int) (h : ∀ v, v < N → f v ≤ 1) (hs : sumTo N f = (N : Int)) :
    ∀ v, v < N → f v = 1 := by
  induction N with
  | zero => intro v hv; omega
  | succ N ih =>
    simp only [sumTo] at hs
    have h1 := sumTo_le_of_le_one N f (fun v hv => h v (by omega))
    have h2 := h N (by omega)
    intro v hv
    by_cases hvN : v = N
    · subst hvN; omega
    · exact ih (fun v hv => h v (by omega)) (by omega) v (by omega)

/-- The pigeonhole principle, for lists. -/
theorem perm_range_of_inj (N : Nat) (φ : Nat → Nat) (hlt : ∀ x, x < N → φ x < N)
    (hinj : ∀ x y, x < N → y < N → φ x = φ y → x = y) :
    ((List.range N).map φ).Perm (List.range N) := by
  have hmem : ∀ x ∈ (List.range N).map φ, x < N := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hlt y hy
  have hle : ∀ v, v < N → (((List.range N).map φ).count v : Int) ≤ 1 := by
    intro v _
    have hc : ((List.range N).map φ).count v ≤ 1 := by
      rw [List.count_eq_countP, List.countP_map]
      by_cases hex : ∃ x, x < N ∧ φ x = v
      · obtain ⟨x₀, hx₀, rfl⟩ := hex
        have e : List.countP ((fun x => x == φ x₀) ∘ φ) (List.range N)
            = List.countP (fun x => x == x₀) (List.range N) := by
          apply List.countP_congr
          intro x hx
          have hxN := List.mem_range.mp hx
          simp only [Function.comp_apply, beq_iff_eq]
          exact ⟨fun h => hinj x x₀ hxN hx₀ h, fun h => by rw [h]⟩
        rw [e, ← List.count_eq_countP, List.count_range]
        split <;> omega
      · have e : List.countP ((fun x => x == v) ∘ φ) (List.range N) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx h
          simp only [Function.comp_apply, beq_iff_eq] at h
          exact hex ⟨x, List.mem_range.mp hx, h⟩
        omega
    omega
  have hsum := sumTo_count N ((List.range N).map φ) hmem
  have hone := all_one_of_sum N _ hle (by rw [hsum]; simp)
  rw [List.perm_iff_count]
  intro v
  rw [List.count_range]
  by_cases hv : v < N
  · have := hone v hv
    simp only [hv, ite_true]
    omega
  · have e : ((List.range N).map φ).count v = 0 := List.count_eq_zero.mpr (fun hm => hv (hmem v hm))
    simp [hv, e]

/-! ## From an orthogonal array of strength three -/

/-- An orthogonal array of strength three with `s^3` rows, `k` columns and the symbols `0, …, s - 1`:
in three different columns, every ordered triple of symbols occurs in exactly one row. -/
def IsOA3 (s k : Nat) (B : Nat → Nat → Nat) : Prop :=
  (∀ i, i < s * s * s → ∀ j, j < k → B i j < s) ∧
  (∀ j₀, j₀ < k → ∀ j₁, j₁ < k → ∀ j₂, j₂ < k → j₀ ≠ j₁ → j₀ ≠ j₂ → j₁ ≠ j₂ →
    ((List.range (s * s * s)).map (fun i => (B i j₀ * s + B i j₁) * s + B i j₂)).Perm
      (List.range (s * s * s)))

/-- Two different columns, centred, are orthogonal. -/
theorem oa3_cross {s k : Nat} {B : Nat → Nat → Nat} (h : IsOA3 s k B) (hk : 3 ≤ k) {x y : Nat}
    (hx : x < k) (hy : y < k) (hne : x ≠ y) :
    sumTo (s * s * s) (fun i => cen s (B i x) * cen s (B i y)) = 0 := by
  have hz : ∃ z, z < k ∧ x ≠ z ∧ y ≠ z := by
    by_cases h0 : x ≠ 0 ∧ y ≠ 0
    · exact ⟨0, by omega, by omega, by omega⟩
    · by_cases h1 : x ≠ 1 ∧ y ≠ 1
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hz
  have e1 : sumTo (s * s * s) (fun i => cen s (B i x) * cen s (B i y))
      = sumTo (s * s * s) (fun i => (fun t : Nat => cen s (t / s / s) * cen s (t / s % s))
          ((B i x * s + B i y) * s + B i z)) := by
    apply sumTo_congr
    intro i hi
    have hy' := h.1 i hi y hy
    have hz' := h.1 i hi z hz
    simp only [digit_div hz', digit_div hy', digit_mod hy']
  rw [e1, sumTo_perm (h.2 x hx y hy z hz hne hxz hyz) (fun t : Nat => cen s (t / s / s) * cen s (t / s % s)),
    sumTo_mul]
  rw [sumTo_congr (g := fun u => (s : Int) * (cen s (u / s) * cen s (u % s))) (fun u _ => by
    rw [sumTo_congr (g := fun _ => cen s (u / s) * cen s (u % s)) (fun c hc => by simp only [digit_div hc]),
      sumTo_const])]
  rw [sumTo_const_mul, sumTo_mul]
  rw [sumTo_congr (g := fun _ => 0) (fun a _ => by
    rw [sumTo_congr (g := fun b => cen s a * cen s b) (fun b hb => by simp only [digit_div hb, digit_mod hb]),
      sumTo_const_mul, sumTo_cen]
    simp)]
  rw [sumTo_zero]
  simp

theorem sumTo_bilin3 (n : Nat) (a b c d e f : Nat → Int) (α₁ β₁ γ₁ α₂ β₂ γ₂ : Int) :
    sumTo n (fun i => (α₁ * a i + β₁ * b i + γ₁ * c i) * (α₂ * d i + β₂ * e i + γ₂ * f i))
      = α₁ * α₂ * sumTo n (fun i => a i * d i) + α₁ * β₂ * sumTo n (fun i => a i * e i)
        + α₁ * γ₂ * sumTo n (fun i => a i * f i)
        + β₁ * α₂ * sumTo n (fun i => b i * d i) + β₁ * β₂ * sumTo n (fun i => b i * e i)
        + β₁ * γ₂ * sumTo n (fun i => b i * f i)
        + γ₁ * α₂ * sumTo n (fun i => c i * d i) + γ₁ * β₂ * sumTo n (fun i => c i * e i)
        + γ₁ * γ₂ * sumTo n (fun i => c i * f i) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; rw [ih]; grind

/-- Column `m` of the design: the columns `3m`, `3m + 1`, `3m + 2` of the array as three digits. -/
def cubeEntry (s : Nat) (B : Nat → Nat → Nat) (i m : Nat) : Int :=
  ((s : Int) * (s : Int)) * cen s (B i (3 * m)) + (s : Int) * cen s (B i (3 * m + 1))
    + 1 * cen s (B i (3 * m + 2))

theorem oa3_isOLH {s k : Nat} {B : Nat → Nat → Nat} (h : IsOA3 s k B) :
    IsOLH (s * s * s) (k / 3) (mkRows (s * s * s) (k / 3) (cubeEntry s B)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mkRows]
  · intro r hr
    simp only [mkRows, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · intro m hm
    rw [col_mkRows _ _ _ _ hm, levels_eq]
    have e : (List.range (s * s * s)).map (fun i => cubeEntry s B i m)
        = ((List.range (s * s * s)).map (fun i => (B i (3 * m) * s + B i (3 * m + 1)) * s + B i (3 * m + 2))).map
            (fun t : Nat => 2 * (t : Int) - (((s * s * s : Nat) : Int) - 1)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, cubeEntry, cen]
      push_cast
      grind
    rw [e]
    exact (h.2 (3 * m) (by omega) (3 * m + 1) (by omega) (3 * m + 2) (by omega) (by omega) (by omega)
      (by omega)).map _
  · intro m₁ hm₁ m₂ hm₂ hne
    rw [col_mkRows _ _ _ _ hm₁, col_mkRows _ _ _ _ hm₂, dot_map_range]
    simp only [cubeEntry]
    rw [sumTo_bilin3]
    have hk : 3 ≤ k := by omega
    rw [oa3_cross h hk (x := 3 * m₁) (y := 3 * m₂) (by omega) (by omega) (by omega),
      oa3_cross h hk (x := 3 * m₁) (y := 3 * m₂ + 1) (by omega) (by omega) (by omega),
      oa3_cross h hk (x := 3 * m₁) (y := 3 * m₂ + 2) (by omega) (by omega) (by omega),
      oa3_cross h hk (x := 3 * m₁ + 1) (y := 3 * m₂) (by omega) (by omega) (by omega),
      oa3_cross h hk (x := 3 * m₁ + 1) (y := 3 * m₂ + 1) (by omega) (by omega) (by omega),
      oa3_cross h hk (x := 3 * m₁ + 1) (y := 3 * m₂ + 2) (by omega) (by omega) (by omega),
      oa3_cross h hk (x := 3 * m₁ + 2) (y := 3 * m₂) (by omega) (by omega) (by omega),
      oa3_cross h hk (x := 3 * m₁ + 2) (y := 3 * m₂ + 1) (by omega) (by omega) (by omega),
      oa3_cross h hk (x := 3 * m₁ + 2) (y := 3 * m₂ + 2) (by omega) (by omega) (by omega)]
    simp

/-! ## Primes -/

/-- `q` is a prime number. -/
def IsPrime (q : Nat) : Prop := 2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

theorem prime_dvd_mul {q : Nat} (hq : IsPrime q) {a b : Int} (h : (q : Int) ∣ a * b)
    (ha : ¬ (q : Int) ∣ a) : (q : Int) ∣ b := by
  rw [Int.ofNat_dvd_left] at h ha ⊢
  rw [Int.natAbs_mul] at h
  have hg : Nat.gcd q a.natAbs = 1 := by
    rcases hq.2 _ (Nat.gcd_dvd_left q a.natAbs) with h1 | h1
    · exact h1
    · have h2 := Nat.gcd_dvd_right q a.natAbs
      rw [h1] at h2
      exact absurd h2 ha
  exact Nat.Coprime.dvd_of_dvd_mul_left hg h

theorem not_dvd_of_small {q : Nat} {d : Int} (h0 : d ≠ 0) (hlt : d.natAbs < q) : ¬ (q : Int) ∣ d :=
  fun h => h0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hlt))

/-- A polynomial of degree at most two with small coefficients and three roots modulo a prime is zero. -/
theorem quad_three_roots {q : Nat} (hq : IsPrime q) {A B C t₀ t₁ t₂ : Int}
    (hA : A.natAbs < q) (hB : B.natAbs < q) (hC : C.natAbs < q)
    (h10 : ¬ (q : Int) ∣ t₁ - t₀) (h20 : ¬ (q : Int) ∣ t₂ - t₀) (h21 : ¬ (q : Int) ∣ t₂ - t₁)
    (r₀ : (q : Int) ∣ A + t₀ * B + t₀ * t₀ * C) (r₁ : (q : Int) ∣ A + t₁ * B + t₁ * t₁ * C)
    (r₂ : (q : Int) ∣ A + t₂ * B + t₂ * t₂ * C) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have e1 : (q : Int) ∣ (t₁ - t₀) * (B + (t₁ + t₀) * C) := by
    have h := Int.dvd_sub r₁ r₀
    have e : (A + t₁ * B + t₁ * t₁ * C) - (A + t₀ * B + t₀ * t₀ * C) = (t₁ - t₀) * (B + (t₁ + t₀) * C) := by
      grind
    rwa [e] at h
  have e2 : (q : Int) ∣ (t₂ - t₀) * (B + (t₂ + t₀) * C) := by
    have h := Int.dvd_sub r₂ r₀
    have e : (A + t₂ * B + t₂ * t₂ * C) - (A + t₀ * B + t₀ * t₀ * C) = (t₂ - t₀) * (B + (t₂ + t₀) * C) := by
      grind
    rwa [e] at h
  have f1 := prime_dvd_mul hq e1 h10
  have f2 := prime_dvd_mul hq e2 h20
  have e3 : (q : Int) ∣ (t₂ - t₁) * C := by
    have h := Int.dvd_sub f2 f1
    have e : (B + (t₂ + t₀) * C) - (B + (t₁ + t₀) * C) = (t₂ - t₁) * C := by grind
    rwa [e] at h
  have hC0 : C = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (prime_dvd_mul hq e3 h21) (by simpa using hC)
  subst hC0
  have hB0 : B = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (by simpa using f1) (by simpa using hB)
  subst hB0
  have hA0 : A = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (by simpa using r₀) (by simpa using hA)
  exact ⟨hA0, rfl, rfl⟩

theorem dvd_sub_of_mod_eq {q u v : Nat} (h : u % q = v % q) : (q : Int) ∣ (u : Int) - (v : Int) := by
  have h' : (u : Int) % (q : Int) = (v : Int) % (q : Int) := by
    rw [← Int.natCast_emod, ← Int.natCast_emod, h]
  exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h')

/-- Three values of `a + t b + t² c` modulo a prime determine the digits `a`, `b`, `c`. -/
theorem digits_of_values {q : Nat} (hq : IsPrime q) {t₀ t₁ t₂ a b c a' b' c' : Nat}
    (h₀ : t₀ < q) (h₁ : t₁ < q) (h₂ : t₂ < q) (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h12 : t₁ ≠ t₂)
    (ha : a < q) (hb : b < q) (hc : c < q) (ha' : a' < q) (hb' : b' < q) (hc' : c' < q)
    (e₀ : (a + t₀ * b + t₀ * t₀ * c) % q = (a' + t₀ * b' + t₀ * t₀ * c') % q)
    (e₁ : (a + t₁ * b + t₁ * t₁ * c) % q = (a' + t₁ * b' + t₁ * t₁ * c') % q)
    (e₂ : (a + t₂ * b + t₂ * t₂ * c) % q = (a' + t₂ * b' + t₂ * t₂ * c') % q) :
    a = a' ∧ b = b' ∧ c = c' := by
  have r : ∀ t : Nat, (a + t * b + t * t * c) % q = (a' + t * b' + t * t * c') % q →
      (q : Int) ∣ ((a : Int) - (a' : Int)) + (t : Int) * ((b : Int) - (b' : Int))
        + (t : Int) * (t : Int) * ((c : Int) - (c' : Int)) := by
    intro t e
    have h := dvd_sub_of_mod_eq e
    have e' : ((a + t * b + t * t * c : Nat) : Int) - ((a' + t * b' + t * t * c' : Nat) : Int)
        = ((a : Int) - (a' : Int)) + (t : Int) * ((b : Int) - (b' : Int))
          + (t : Int) * (t : Int) * ((c : Int) - (c' : Int)) := by
      push_cast
      grind
    rwa [e'] at h
  have key := quad_three_roots hq (A := (a : Int) - (a' : Int)) (B := (b : Int) - (b' : Int))
    (C := (c : Int) - (c' : Int)) (t₀ := (t₀ : Int)) (t₁ := (t₁ : Int)) (t₂ := (t₂ : Int))
    (by omega) (by omega) (by omega)
    (not_dvd_of_small (by omega) (by omega)) (not_dvd_of_small (by omega) (by omega))
    (not_dvd_of_small (by omega) (by omega)) (r t₀ e₀) (r t₁ e₁) (r t₂ e₂)
  omega

/-! ## The array over a prime field -/

/-- The value at `t` of the polynomial whose coefficients are the three digits of `x` in base `q`. -/
def vdm (q x t : Nat) : Nat := (x / q / q + t * (x / q % q) + t * t * (x % q)) % q

theorem digits3 (q x : Nat) : (x / q / q * q + x / q % q) * q + x % q = x := by
  have h1 := Nat.div_add_mod (x / q) q
  have h2 := Nat.div_add_mod x q
  rw [Nat.mul_comm] at h1 h2
  rw [h1, h2]

theorem digit_lt {m s u c : Nat} (hu : u < m) (hc : c < s) : u * s + c < m * s :=
  calc u * s + c < u * s + s := by omega
    _ = (u + 1) * s := by rw [Nat.succ_mul]
    _ ≤ m * s := Nat.mul_le_mul_right s hu

theorem vdm_oa3 {q : Nat} (hq : IsPrime q) : IsOA3 q q (vdm q) := by
  have hq0 : 0 < q := by have := hq.1; omega
  refine ⟨fun i _ j _ => Nat.mod_lt _ hq0, ?_⟩
  intro t₀ h₀ t₁ h₁ t₂ h₂ h01 h02 h12
  apply perm_range_of_inj
  · intro x _
    exact digit_lt (digit_lt (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0)) (Nat.mod_lt _ hq0)
  · intro x x' hx hx' e
    have lt : ∀ y t, vdm q y t < q := fun y t => Nat.mod_lt _ hq0
    have v₂ : vdm q x t₂ = vdm q x' t₂ := by
      have h := congrArg (fun n => n % q) e
      simp only [digit_mod (lt x t₂), digit_mod (lt x' t₂)] at h
      exact h
    have e' : vdm q x t₀ * q + vdm q x t₁ = vdm q x' t₀ * q + vdm q x' t₁ := by
      have h := congrArg (fun n => n / q) e
      simp only [digit_div (lt x t₂), digit_div (lt x' t₂)] at h
      exact h
    have v₁ : vdm q x t₁ = vdm q x' t₁ := by
      have h := congrArg (fun n => n % q) e'
      simp only [digit_mod (lt x t₁), digit_mod (lt x' t₁)] at h
      exact h
    have v₀ : vdm q x t₀ = vdm q x' t₀ := by
      have h := congrArg (fun n => n / q) e'
      simp only [digit_div (lt x t₁), digit_div (lt x' t₁)] at h
      exact h
    have dig : ∀ y, y < q * q * q → y / q / q < q := by
      intro y hy
      rw [Nat.mul_assoc] at hy
      exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hy)
    obtain ⟨ea, eb, ec⟩ := digits_of_values hq h₀ h₁ h₂ h01 h02 h12 (dig x hx) (Nat.mod_lt _ hq0)
      (Nat.mod_lt _ hq0) (dig x' hx') (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0) v₀ v₁ v₂
    have d1 := digits3 q x
    have d2 := digits3 q x'
    rw [ea, eb, ec] at d1
    exact d1.symm.trans d2

/-- **A design with `q^3` runs and `q / 3` columns for every prime `q`.** -/
theorem exists_cube {q : Nat} (hq : IsPrime q) : ∃ D : List (List Int), IsOLH (q * q * q) (q / 3) D :=
  ⟨_, oa3_isOLH (vdm_oa3 hq)⟩

end OLH
