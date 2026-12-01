import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Theorem3.Plus
import Theorem5.Rule

/-!
# The designs of Theorem 3 (b) attain the distance bound of Theorem 5

`Theorem3/Plus.lean` builds, for `k ≥ 1` and `t ≥ 0`, an orthogonal Latin hypercube with `n = 2^(2^k + t)`
runs and `n - 2^(t+1)` columns: `t` steps, each of which adds one two-level factor, applied to the
design of the rule.  Here:

* `design_class_distances`: a design whose columns use only functionals `pre ++ w` with `pre` of
  length `c`, `w` of length `d` and `w ≠ 0`.  Its runs split into `2^c` classes by their first `c`
  bits; every column sums to zero on every class, so by `OLHDist.two_distances` two runs of the same
  class are at squared distance `2S` and two runs of different classes at `2kS/n`.
* `sufSys_step`, `sufSys_iter`: the step of `Theorem3/Plus.lean` keeps this form of the functionals, with
  `c + 1` in place of `c`.
* `rule_plus_two_distances`, `pow_two_attains_all`: so every design of the rule with `t` steps has
  the two distances, with the `2^(t+1)` classes given by the first `t + 1` bits of the run, and it
  attains the bound of `OLHDist.maximin_bound`.

For `t = 0` this is `rule_two_distances` of `Theorem5/Rule.lean`.
-/

open Finset

namespace OLHDist

open OLH

/-! ## Functionals with a non-zero tail -/

/-- `y = pre ++ w` with `pre` of length `c`, `w` of length `d`, and `w` not zero. -/
def SufOK (c d : ℕ) (y : List Bool) : Prop :=
  ∃ pre w : List Bool, y = pre ++ w ∧ pre.length = c ∧ w.length = d ∧ w ≠ List.replicate d false

theorem sufOK_cons (c d : ℕ) (b : Bool) (y : List Bool) (h : SufOK c d y) :
    SufOK (c + 1) d (b :: y) := by
  obtain ⟨pre, w, rfl, h1, h2, h3⟩ := h
  exact ⟨b :: pre, w, rfl, by simp [h1], h2, h3⟩

/-- All functionals and all marks of a system have a non-zero tail of length `d`. -/
def SufSys (c d : ℕ) (P : List MCol) : Prop :=
  ∀ col ∈ P, (∀ a ∈ col.1, SufOK c d a.2) ∧ SufOK c d col.2

theorem sufSys_step (c d : ℕ) (C : ℤ) (P D : List MCol) (hP : SufSys c d P)
    (hD : SufSys c d D) : SufSys (c + 1) d (stepG C P D) := by
  intro col hcol
  unfold stepG at hcol
  rcases List.mem_append.mp hcol with h | h
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp h
    obtain ⟨h1, h2⟩ := hP c0 hc0
    refine ⟨?_, sufOK_cons c d false _ h2⟩
    intro a ha
    change a ∈ lift false c0.1 ++ [(C, true :: c0.2)] at ha
    rcases List.mem_append.mp ha with h3 | h3
    · unfold lift at h3
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp h3
      exact sufOK_cons c d false _ (h1 a0 ha0)
    · rw [List.mem_singleton] at h3
      rw [h3]
      exact sufOK_cons c d true _ h2
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp h
    obtain ⟨h1, h2⟩ := hD c0 hc0
    refine ⟨?_, sufOK_cons c d true _ h2⟩
    intro a ha
    change a ∈ (-C, false :: c0.2) :: lift true c0.1 at ha
    rcases List.mem_cons.mp ha with h3 | h3
    · rw [h3]
      exact sufOK_cons c d false _ h2
    · unfold lift at h3
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp h3
      exact sufOK_cons c d true _ (h1 a0 ha0)

theorem sufSys_iter (d : ℕ) : ∀ (t m c : ℕ) (P D : List MCol), SufSys c d P → SufSys c d D →
    SufSys (c + t) d (iterPD t m (P, D)).1 ∧ SufSys (c + t) d (iterPD t m (P, D)).2
  | 0, _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | t + 1, m, c, P, D, h1, h2 => by
      have := sufSys_iter d t (m + 1) (c + 1) _ _ (sufSys_step c d (2 ^ m) P D h1 h2)
        (sufSys_step c d (-(2 ^ m)) D P h2 h1)
      have e : c + (t + 1) = c + 1 + t := by omega
      rw [e]
      exact this

/-! ## Classes of runs -/

/-- The number whose binary digits are the first `c` bits of `x`, the first bit lowest. -/
def code : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | c + 1, false :: x => 2 * code c x
  | c + 1, true :: x => 2 * code c x + 1

/-- The class of the run `i` of a design with `2^m` runs: its first `c` bits. -/
def classOf (c m i : ℕ) : ℕ := code c (run m i)

theorem code_parity (c : ℕ) (l : List Bool) :
    code (c + 1) l % 2 = if l.headD false then 1 else 0 := by
  cases l with
  | nil => rfl
  | cons b x =>
    cases b
    · show 2 * code c x % 2 = 0
      omega
    · show (2 * code c x + 1) % 2 = 1
      omega

theorem classOf_mod_two (c m i : ℕ) : classOf (c + 1) m i % 2 = halfOf m i :=
  code_parity c (run m i)

theorem run_mem (m i : ℕ) (hi : i < 2 ^ m) : run m i ∈ allBits m := by
  have hi' : i < (allBits m).length := by rw [length_allBits]; exact hi
  have e : run m i = (allBits m)[i] := by
    unfold run
    simp [List.getD_eq_getElem?_getD, hi']
  rw [e]
  exact List.getElem_mem hi'

/-- The first `c` bits of a run are the code of a list of length `c`. -/
theorem exists_prefix (d : ℕ) : ∀ (c : ℕ) (x : List Bool), x ∈ allBits (d + c) →
    ∃ p : List Bool, p.length = c ∧ code c x = code c p
  | 0, _, _ => ⟨[], rfl, rfl⟩
  | c + 1, x, hx => by
      obtain ⟨b, x', rfl, hx'⟩ := cons_mem_allBits (d + c) x hx
      obtain ⟨p, hp, e⟩ := exists_prefix d c x' hx'
      refine ⟨b :: p, by simp [hp], ?_⟩
      cases b
      · show 2 * code c x' = 2 * code c p
        rw [e]
      · show 2 * code c x' + 1 = 2 * code c p + 1
        rw [e]

/-- A sum over the runs of one class is a sum over the last `d` bits. -/
theorem sum_class (d : ℕ) : ∀ (c : ℕ) (p : List Bool), p.length = c → ∀ F : List Bool → ℤ,
    ((allBits (d + c)).map (fun x => if code c x = code c p then F x else 0)).sum
      = ((allBits d).map (fun ξ => F (p ++ ξ))).sum
  | 0, p, hp, F => by
      have hp0 : p = [] := List.length_eq_zero_iff.mp hp
      subst hp0
      rfl
  | c + 1, [], hp, F => by simp at hp
  | c + 1, b0 :: p, hp, F => by
      have hp' : p.length = c := by simpa using hp
      have ih := sum_class d c p hp' (fun x => F (b0 :: x))
      show ((allBits (d + c + 1)).map
        (fun x => if code (c + 1) x = code (c + 1) (b0 :: p) then F x else 0)).sum = _
      rw [sum_allBits_succ]
      cases b0
      · have e1 : (fun ξ : List Bool =>
            if code (c + 1) (false :: ξ) = code (c + 1) (false :: p) then F (false :: ξ) else 0)
            = fun ξ => if code c ξ = code c p then F (false :: ξ) else 0 := by
          funext ξ
          show (if 2 * code c ξ = 2 * code c p then F (false :: ξ) else 0) = _
          by_cases h : code c ξ = code c p
          · rw [h]
            simp only [↓reduceIte]
          · have h' : ¬ (2 * code c ξ = 2 * code c p) := by omega
            simp only [h, h', ↓reduceIte]
        have e2 : (fun ξ : List Bool =>
            if code (c + 1) (true :: ξ) = code (c + 1) (false :: p) then F (true :: ξ) else 0)
            = fun _ => 0 := by
          funext ξ
          show (if 2 * code c ξ + 1 = 2 * code c p then F (true :: ξ) else 0) = 0
          have h' : ¬ (2 * code c ξ + 1 = 2 * code c p) := by omega
          simp only [h', ↓reduceIte]
        rw [e1, e2, ih]
        simp
      · have e1 : (fun ξ : List Bool =>
            if code (c + 1) (true :: ξ) = code (c + 1) (true :: p) then F (true :: ξ) else 0)
            = fun ξ => if code c ξ = code c p then F (true :: ξ) else 0 := by
          funext ξ
          show (if 2 * code c ξ + 1 = 2 * code c p + 1 then F (true :: ξ) else 0) = _
          by_cases h : code c ξ = code c p
          · rw [h]
            simp only [↓reduceIte]
          · have h' : ¬ (2 * code c ξ + 1 = 2 * code c p + 1) := by omega
            simp only [h, h', ↓reduceIte]
        have e2 : (fun ξ : List Bool =>
            if code (c + 1) (false :: ξ) = code (c + 1) (true :: p) then F (false :: ξ) else 0)
            = fun _ => 0 := by
          funext ξ
          show (if 2 * code c ξ = 2 * code c p + 1 then F (false :: ξ) else 0) = 0
          have h' : ¬ (2 * code c ξ = 2 * code c p + 1) := by omega
          simp only [h', ↓reduceIte]
        rw [e1, e2, ih]
        simp

/-! ## Contrasts on a class -/

theorem chi_append : ∀ (pre p : List Bool) (w ξ : List Bool), pre.length = p.length →
    chi (pre ++ w) (p ++ ξ) = chi pre p * chi w ξ
  | [], [], w, ξ, _ => by
      have e : chi [] [] = 1 := rfl
      show chi w ξ = chi [] [] * chi w ξ
      rw [e, one_mul]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: pre, b :: p, w, ξ, h => by
      have h' : pre.length = p.length := by simpa using h
      have ih := chi_append pre p w ξ h'
      cases b
      · show chi (a :: (pre ++ w)) (false :: (p ++ ξ)) = chi (a :: pre) (false :: p) * chi w ξ
        rw [chi_cons_false, chi_cons_false, ih]
      · show chi (a :: (pre ++ w)) (true :: (p ++ ξ)) = chi (a :: pre) (true :: p) * chi w ξ
        rw [chi_cons_true, chi_cons_true, ih, mul_assoc]

/-- A column whose functionals have a non-zero tail sums to zero over the runs with a given
prefix. -/
theorem prefix_class_sum (c d : ℕ) (p : List Bool) (hp : p.length = c) : ∀ s : List (ℤ × List Bool),
    (∀ a ∈ s, SufOK c d a.2) → ((allBits d).map (fun ξ => colval s (p ++ ξ))).sum = 0
  | [], _ => by
      have e : (fun ξ : List Bool => colval [] (p ++ ξ)) = fun _ => 0 := by
        funext ξ
        rfl
      rw [e]
      simp
  | a :: s, h => by
      have ih := prefix_class_sum c d p hp s (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
      obtain ⟨pre, w, e, hpre, hw, hne⟩ := h a List.mem_cons_self
      have e1 : (fun ξ : List Bool => colval (a :: s) (p ++ ξ)) =
          fun ξ => a.1 * chi a.2 (p ++ ξ) + colval s (p ++ ξ) := by
        funext ξ
        rfl
      have e2 : ((allBits d).map (fun ξ => chi a.2 (p ++ ξ))).sum = 0 := by
        rw [e]
        have e3 : (fun ξ : List Bool => chi (pre ++ w) (p ++ ξ)) =
            fun ξ => chi pre p * chi w ξ := by
          funext ξ
          exact chi_append pre p w ξ (by rw [hpre, hp])
        rw [e3, List.sum_map_mul_left, sum_chi d w hw hne, mul_zero]
      rw [e1, List.sum_map_add, ih, add_zero, List.sum_map_mul_left, e2, mul_zero]

/-! ## The two distances -/

/-- A design with `2^m` runs, `m = d + c`, and `2^m - 2^c` columns whose functionals all have a
non-zero tail of length `d`: two runs with the same first `c` bits are at squared distance `2S`,
two runs with different first `c` bits at squared distance `2kS/n`. -/
theorem design_class_distances (c d m K : ℕ) (hm : m = d + c) (hm1 : 1 ≤ m)
    (specs : List (List (ℤ × List Bool)))
    (hK : specs.length = K) (hK2 : K + 2 ^ c = 2 ^ m)
    (h : IsOLH (2 ^ m) K (design m specs))
    (hfun : ∀ s ∈ specs, ∀ a ∈ s, SufOK c d a.2) :
    ∀ i j, i < 2 ^ m → j < 2 ^ m → i ≠ j →
      (classOf c m i = classOf c m j →
        3 * sqdist ((design m specs).getD i []) ((design m specs).getD j []) =
          2 * ((2 ^ m : ℕ) : ℤ) * ((((2 ^ m : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (classOf c m i ≠ classOf c m j →
        3 * sqdist ((design m specs).getD i []) ((design m specs).getD j []) =
          2 * (K : ℤ) * ((((2 ^ m : ℕ) : ℤ)) ^ 2 - 1)) := by
  subst hm
  have hn2 : 2 ≤ 2 ^ (d + c) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (d + c) := Nat.pow_le_pow_right (by norm_num) hm1
  have hN := colN_pos (2 ^ (d + c)) hn2
  have hpow : 2 ^ (d + c) = 2 ^ d * 2 ^ c := pow_add 2 d c
  -- the size of a class
  have hs : ∀ i ∈ range (2 ^ (d + c)), ∑ j ∈ range (2 ^ (d + c)),
      (if classOf c (d + c) j = classOf c (d + c) i then (1 : ℤ) else 0) = (2 ^ d : ℕ) := by
    intro i hi
    obtain ⟨p, hp, ep⟩ := exists_prefix d c (run (d + c) i) (run_mem _ _ (mem_range.mp hi))
    have e := sum_runs (d + c)
      (fun x => if code c x = code c p then (1 : ℤ) else 0)
    have e' : ∑ j ∈ range (2 ^ (d + c)),
        (if classOf c (d + c) j = classOf c (d + c) i then (1 : ℤ) else 0) =
        ∑ j ∈ range (2 ^ (d + c)), (fun x : List Bool =>
          if code c x = code c p then (1 : ℤ) else 0) (run (d + c) j) := by
      apply Finset.sum_congr rfl
      intro j _
      show (if code c (run (d + c) j) = code c (run (d + c) i) then (1 : ℤ) else 0) = _
      rw [ep]
    rw [e', e, sum_class d c p hp (fun _ => (1 : ℤ))]
    simp [length_allBits]
  -- every column sums to zero on every class
  have hg : ∀ l ∈ range K, ∀ i ∈ range (2 ^ (d + c)), ∑ j ∈ range (2 ^ (d + c)),
      (if classOf c (d + c) j = classOf c (d + c) i then ent (design (d + c) specs) j l else 0)
        = 0 := by
    intro l hl i hi
    have hl' : l < specs.length := by rw [hK]; exact mem_range.mp hl
    obtain ⟨p, hp, ep⟩ := exists_prefix d c (run (d + c) i) (run_mem _ _ (mem_range.mp hi))
    have e' : ∑ j ∈ range (2 ^ (d + c)),
        (if classOf c (d + c) j = classOf c (d + c) i then ent (design (d + c) specs) j l else 0) =
        ∑ j ∈ range (2 ^ (d + c)), (fun x : List Bool =>
          if code c x = code c p then colval specs[l] x else 0) (run (d + c) j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ent_design (d + c) specs (mem_range.mp hj) l]
      have e2 : (specs.map (fun s => colval s (run (d + c) j))).getD l 0 =
          colval specs[l] (run (d + c) j) := by
        simp [List.getD_eq_getElem?_getD, hl']
      rw [e2]
      show (if code c (run (d + c) j) = code c (run (d + c) i) then _ else 0) = _
      rw [ep]
    have e := sum_runs (d + c) (fun x : List Bool =>
      if code c x = code c p then colval specs[l] x else 0)
    rw [e', e, sum_class d c p hp (fun x => colval specs[l] x)]
    exact prefix_class_sum c d p hp specs[l] (hfun _ (List.getElem_mem hl'))
  have hns : (((2 ^ d : ℕ) : ℤ)) * ((((2 ^ (d + c) : ℕ) : ℤ)) - (K : ℤ)) =
      ((2 ^ (d + c) : ℕ) : ℤ) := by
    have e : ((2 ^ (d + c) : ℕ) : ℤ) - (K : ℤ) = ((2 ^ c : ℕ) : ℤ) := by
      have e0 : ((2 ^ (d + c) : ℕ) : ℤ) = (K : ℤ) + ((2 ^ c : ℕ) : ℤ) := by exact_mod_cast hK2.symm
      linarith
    rw [e]
    exact_mod_cast hpow.symm
  have htd := two_distances (2 ^ (d + c)) K (ent (design (d + c) specs)) (colN (2 ^ (d + c)))
    (olh_orth h) (classOf c (d + c)) (2 ^ d) hs hg hN (Nat.two_pow_pos d) hns
  intro i j hi hj hij
  have h3 := three_colN (2 ^ (d + c))
  have hn0 : (0 : ℤ) < ((2 ^ (d + c) : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 2 ^ (d + c))
  obtain ⟨hsame, hdiff⟩ := htd i (mem_range.mpr hi) j (mem_range.mpr hj) hij
  rw [olh_sqdist h i j hi hj]
  constructor
  · intro hc
    rw [hsame hc]
    linarith
  · intro hc
    have e := hdiff hc
    have e2 : ((2 ^ (d + c) : ℕ) : ℤ) * (3 * E K (ent (design (d + c) specs)) i j) =
        ((2 ^ (d + c) : ℕ) : ℤ) * (2 * (K : ℤ) * ((((2 ^ (d + c) : ℕ) : ℤ)) ^ 2 - 1)) := by
      calc ((2 ^ (d + c) : ℕ) : ℤ) * (3 * E K (ent (design (d + c) specs)) i j)
          = 3 * (((2 ^ (d + c) : ℕ) : ℤ) * E K (ent (design (d + c) specs)) i j) := by ring
        _ = 3 * (2 * (K : ℤ) * colN (2 ^ (d + c))) := by rw [e]
        _ = 2 * (K : ℤ) * (3 * colN (2 ^ (d + c))) := by ring
        _ = 2 * (K : ℤ) * (((2 ^ (d + c) : ℕ) : ℤ) * ((((2 ^ (d + c) : ℕ) : ℤ)) ^ 2 - 1)) := by
            rw [h3]
        _ = _ := by ring
    exact mul_left_cancel₀ (ne_of_gt hn0) e2

/-- From an adjoint pair whose functionals have the form `ε :: w` with `w ≠ 0`: after `t` steps
the runs split into `2^(t+1)` classes by their first `t + 1` bits, with the two distances. -/
theorem adj_two_distances (d m K t : ℕ) (hm : m = d + 1) (P Dd : List MCol) (hA : Adj m P Dd)
    (hP : P.length = K) (hD : Dd.length = K) (hK : K + 2 = 2 ^ m)
    (hsP : SufSys 1 d P) (hsD : SufSys 1 d Dd) :
    ∃ rows : List (List ℤ), IsOLH (2 ^ (m + t)) (2 ^ t * K) rows ∧
      ∀ i j, i < 2 ^ (m + t) → j < 2 ^ (m + t) → i ≠ j →
        (classOf (1 + t) (m + t) i = classOf (1 + t) (m + t) j →
          3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (m + t) : ℕ) : ℤ) * ((((2 ^ (m + t) : ℕ) : ℤ)) ^ 2 - 1)) ∧
        (classOf (1 + t) (m + t) i ≠ classOf (1 + t) (m + t) j →
          3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ t * K : ℕ) : ℤ) * ((((2 ^ (m + t) : ℕ) : ℤ)) ^ 2 - 1)) := by
  have holh := goodSys_isOLH (m + t) (2 ^ t * K) _ (adj_iter t m P Dd hA).1
    (length_iter t m K P Dd hP hD).1
  have hsuf := (sufSys_iter d t m 1 P Dd hsP hsD).1
  have hK2 : 2 ^ t * K + 2 ^ (1 + t) = 2 ^ (m + t) := by
    calc 2 ^ t * K + 2 ^ (1 + t) = 2 ^ t * (K + 2) := by ring
      _ = 2 ^ t * 2 ^ m := by rw [hK]
      _ = 2 ^ (m + t) := by ring
  refine ⟨_, holh, ?_⟩
  exact design_class_distances (1 + t) d (m + t) (2 ^ t * K) (by omega) (by omega) _
    (by rw [List.length_map]; exact (length_iter t m K P Dd hP hD).1) hK2 holh
    (fun s hs a ha => by
      obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hs
      exact (hsuf col hcol).1 a ha)

/-! ## The rule -/

/-- The functionals and the marks of the rule are `ε :: v j`, and the powers `v j` of the
primitive element are not zero. -/
theorem sufSys_rule (k : ℕ) (hk : 2 ≤ k) (D : PrimData k) (h κ Q : ℕ) (A B : List (ℤ × ℕ))
    (e1 e2 : ℕ) : SufSys 1 (2 ^ k - 1) (ruleSys D.v h κ Q A B e1 e2) := by
  have key : ∀ (ε : Bool) (j : ℕ), SufOK 1 (2 ^ k - 1) (ε :: D.v j) := fun ε j =>
    ⟨[ε], D.v j, rfl, rfl, D.len_v j, v_ne_zero k hk D j⟩
  intro col hcol
  unfold ruleSys at hcol
  rcases List.mem_append.mp hcol with h1 | h1
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
    refine ⟨?_, key true _⟩
    intro a ha
    obtain ⟨ε, j', e⟩ := mem_spec D.v h κ _ _ j a ha
    rw [e]
    exact key ε j'
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
    refine ⟨?_, key false _⟩
    intro a ha
    obtain ⟨ε, j', e⟩ := mem_spec D.v h κ _ _ j a ha
    rw [e]
    exact key ε j'

/-- **Two distances for the rule with `t` steps.**  For `k ≥ 2`, `t ≥ 0` and all field data `D`
there is an orthogonal Latin hypercube with `n = 2^(2^k + t)` runs and `n - 2^(t+1)` columns in
which two runs with the same first `t + 1` bits are at squared distance `2S`, and two runs with
different first `t + 1` bits at squared distance `2kS/n`. -/
theorem rule_plus_two_distances (k t : ℕ) (hk : 2 ≤ k) (D : PrimData k) :
    ∃ rows : List (List ℤ),
      IsOLH (2 ^ (2 ^ k + t)) (2 ^ (2 ^ k + t) - 2 ^ (t + 1)) rows ∧
      ∀ i j, i < 2 ^ (2 ^ k + t) → j < 2 ^ (2 ^ k + t) → i ≠ j →
        (classOf (t + 1) (2 ^ k + t) i = classOf (t + 1) (2 ^ k + t) j →
          3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k + t) : ℕ) : ℤ) * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1)) ∧
        (classOf (t + 1) (2 ^ k + t) i ≠ classOf (t + 1) (2 ^ k + t) j →
          3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k + t) - 2 ^ (t + 1) : ℕ) : ℤ)
              * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1)) := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
    rw [Nat.pow_succ]; simp; omega
  have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have hd : (2 ^ k - 1) + 1 = 2 * 2 ^ (k - 1) := by omega
  have hX : 0 < 2 ^ (2 ^ k - 1) := Nat.two_pow_pos _
  have hw := weights_length (k - 1)
  have h1 := weights_abs (k - 1)
  have e0 : 2 ^ (k - 1 + 1) = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ]; omega
  rw [e0] at h1
  have hhQ : 2 ^ (k - 1) ≤ 2 ^ (2 ^ k - 1) - 1 := by
    have a1 : 2 ^ (k - 1) < 2 ^ (2 ^ (k - 1)) := Nat.lt_two_pow_self
    have a2 : 2 ^ (2 ^ (k - 1)) ≤ 2 ^ (2 ^ k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hA := rule_adj (2 ^ (k - 1)) (2 ^ k - 1) (2 ^ (2 ^ k - 1) - 1) hpos hd
    D.v D.kappa D.U D.len_v D.unit_v D.v_eq_iff D.rec_v D.len_U D.inj_U D.adj_U
    (wl (weights (k - 1)).1 0) (wl (weights (k - 1)).2 0)
    (by rw [length_wl]; exact hw.1) (by rw [length_wl]; exact hw.2)
    (fun i hi => mem_wl_pos _ 0 i (by omega) (by rw [hw.1]; omega))
    (fun e he => mem_wl_pos _ 0 e (by omega) (by rw [hw.2]; omega))
    (fun a ha => by have := mem_wl _ 0 a ha; rw [hw.1] at this; omega)
    (fun a ha => by have := mem_wl _ 0 a ha; rw [hw.2] at this; omega)
    (by rw [map_fst_wl, map_fst_wl]; exact h1)
    (fun j j' hj hj' hne => same_zero' _ _ hhQ _ _ hw.1 hw.2 (weights_corr (k - 1)) j j' hj hj' hne)
  rw [← hpow] at hA
  have e2 : 2 * (2 ^ (2 ^ k - 1) - 1) = 2 ^ (2 ^ k) - 2 := by
    have e3 : 2 ^ (2 ^ k) = 2 ^ (2 ^ k - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    omega
  have h4 : 4 ≤ 2 ^ (2 ^ k) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨rows, hr1, hr2⟩ := adj_two_distances (2 ^ k - 1) (2 ^ k) (2 ^ (2 ^ k) - 2) t (by omega)
    _ _ hA (by rw [length_ruleSys, e2]) (by rw [length_ruleSys, e2]) (by omega)
    (sufSys_rule k hk D _ _ _ _ _ _ _) (sufSys_rule k hk D _ _ _ _ _ _ _)
  have e4 : 2 ^ t * 2 ^ (2 ^ k) = 2 ^ (2 ^ k + t) := by rw [Nat.pow_add, Nat.mul_comm]
  have e5 : 2 ^ t * (2 ^ (2 ^ k) - 2) = 2 ^ (2 ^ k + t) - 2 ^ (t + 1) := by
    rw [Nat.mul_sub, e4, Nat.pow_succ]
  rw [e5] at hr1 hr2
  rw [Nat.add_comm 1 t] at hr2
  exact ⟨rows, hr1, hr2⟩

/-- **The designs of the rule with doubling steps attain the distance bound.**  For every `k ≥ 2`
and `t ≥ 0` there is an orthogonal Latin hypercube with `n = 2^(2^k + t)` runs and
`K = n - 2^(t+1)` columns in which every two runs are at squared distance `2S` or `2KS/n`, no two
runs are closer than `2KS/n` (the bound of `maximin_bound`), and two runs are at exactly this
distance. -/
theorem pow_two_attains_all (k t : ℕ) (hk : 2 ≤ k) :
    ∃ rows : List (List ℤ), IsOLH (2 ^ (2 ^ k + t)) (2 ^ (2 ^ k + t) - 2 ^ (t + 1)) rows ∧
      (∀ i j, i < 2 ^ (2 ^ k + t) → j < 2 ^ (2 ^ k + t) → i ≠ j →
        3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k + t) : ℕ) : ℤ) * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1) ∨
          3 * sqdist (rows.getD i []) (rows.getD j []) =
            2 * ((2 ^ (2 ^ k + t) - 2 ^ (t + 1) : ℕ) : ℤ)
              * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1)) ∧
      (∀ i j, i < 2 ^ (2 ^ k + t) → j < 2 ^ (2 ^ k + t) → i ≠ j →
        2 * ((2 ^ (2 ^ k + t) - 2 ^ (t + 1) : ℕ) : ℤ) * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1) ≤
          3 * sqdist (rows.getD i []) (rows.getD j [])) ∧
      (∃ i j, i < 2 ^ (2 ^ k + t) ∧ j < 2 ^ (2 ^ k + t) ∧ i ≠ j ∧
        3 * sqdist (rows.getD i []) (rows.getD j []) =
          2 * ((2 ^ (2 ^ k + t) - 2 ^ (t + 1) : ℕ) : ℤ)
            * ((((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1)) := by
  obtain ⟨D⟩ := primData_exists k hk
  obtain ⟨rows, holh, hd⟩ := rule_plus_two_distances k t hk D
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hM : 2 ^ k + t - 1 + 1 = 2 ^ k + t := by omega
  refine ⟨rows, holh, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    obtain ⟨h1, h2⟩ := hd i j hi hj hij
    by_cases hc : classOf (t + 1) (2 ^ k + t) i = classOf (t + 1) (2 ^ k + t) j
    · exact Or.inl (h1 hc)
    · exact Or.inr (h2 hc)
  · intro i j hi hj hij
    obtain ⟨h1, h2⟩ := hd i j hi hj hij
    by_cases hc : classOf (t + 1) (2 ^ k + t) i = classOf (t + 1) (2 ^ k + t) j
    · rw [h1 hc]
      have hcast : ((2 ^ (2 ^ k + t) - 2 ^ (t + 1) : ℕ) : ℤ) ≤ ((2 ^ (2 ^ k + t) : ℕ) : ℤ) := by
        exact_mod_cast Nat.sub_le _ _
      have hn1 : (1 : ℤ) ≤ ((2 ^ (2 ^ k + t) : ℕ) : ℤ) := by
        exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 ^ k + t))
      have hsq : (0 : ℤ) ≤ (((2 ^ (2 ^ k + t) : ℕ) : ℤ)) ^ 2 - 1 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcast hsq
      linarith
    · rw [h2 hc]
  · have z0 := halfOf_zero (2 ^ k + t - 1)
    have z1 := halfOf_pow (2 ^ k + t - 1)
    rw [hM] at z0 z1
    have e3 : 2 ^ (2 ^ k + t) = 2 ^ (2 ^ k + t - 1) * 2 := by
      conv_lhs => rw [← hM]
      exact pow_succ 2 _
    have hpos := Nat.two_pow_pos (2 ^ k + t - 1)
    refine ⟨0, 2 ^ (2 ^ k + t - 1), by omega, by omega, by omega, ?_⟩
    refine (hd 0 (2 ^ (2 ^ k + t - 1)) (by omega) (by omega) (by omega)).2 ?_
    intro hc
    have c0 := classOf_mod_two t (2 ^ k + t) 0
    have c1 := classOf_mod_two t (2 ^ k + t) (2 ^ (2 ^ k + t - 1))
    rw [z0] at c0
    rw [z1] at c1
    omega

end OLHDist
