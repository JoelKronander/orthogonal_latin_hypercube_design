import RuleMain
/-!
# One more factor: `2^(2^k + t)` runs and `2^(2^k + t) - 2^(t+1)` columns

A column is a weighted list of functionals `y`, standing for `Σ w χ(y)` with `χ y x = (-1)^<y,x>`
(as in `RuleMain.lean`).  A *marked column* is a column with one of its functionals marked.

* `GoodSys m P`: the marked columns `P` are good columns for `m` factors (weights `±1, ..., ±2^(m-1)`,
  the digits determine the run), each contains its mark, different columns are orthogonal and have
  different marks.
* `Adj m P D`: `P` and `D` are good systems, and the coefficient of the mark of `c'` in `c` equals
  the coefficient of the mark of `c` in `c'`, for `c` in `P` and `c'` in `D`.
* `stepG`, `adj_step`: from an adjoint pair for `m` factors an adjoint pair for `m + 1` factors
  with twice as many columns.  With `C = 2^m`, a column `c` of `P` with mark `r` becomes
  `c + C χ(1, r)`, and a column `c'` of `D` with mark `s` becomes `-C χ(0, s) + c'(1, ·)`, where the
  new factor is written first.
* `adj_plus`: `t` steps give an orthogonal Latin hypercube with `2^(m+t)` runs and `2^t K` columns.
* `rule_adj`: the columns of the rule of `RuleMain.lean` and the columns of the rule with the
  second weight sequence reversed form an adjoint pair.
* `rule_plus`: for every `k ≥ 1`, every `t` and all field data `D : PrimData k` there is an
  orthogonal Latin hypercube with `2^(2^k + t)` runs and `2^(2^k + t) - 2^(t+1)` columns.
* `half_columns`: the same step applied to the single contrast of one factor gives `2^(t+1)` runs
  and `2^t` columns.

Core Lean 4 only.
-/
namespace OLH

/-- A column (a weighted list of functionals) together with one marked functional. -/
abbrev MCol := List (Int × List Bool) × List Bool

/-- Put the bit `b` in front of every functional of a column. -/
def lift (b : Bool) (s : List (Int × List Bool)) : List (Int × List Bool) :=
  s.map (fun a => (a.1, b :: a.2))

/-- The coefficient of the functional `y` in the column `s`. -/
def coef (s : List (Int × List Bool)) (y : List Bool) : Int := ipG eqB s [((1 : Int), y)]

theorem eqB_comm (y y' : List Bool) : eqB y y' = eqB y' y := by
  unfold eqB
  exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩

theorem ipG_eqB_comm (s s' : List (Int × List Bool)) : ipG eqB s s' = ipG eqB s' s := by
  rw [ipG_swap]
  exact ipG_congr _ _ _ _ (fun a _ b _ => eqB_comm _ _)

theorem ipG_nil_left {α β : Type} (R : α → β → Bool) (B : List (Int × β)) : ipG R [] B = 0 := rfl

theorem ipG_cons_left {α β : Type} (R : α → β → Bool) (a : Int × α) (A : List (Int × α))
    (B : List (Int × β)) : ipG R (a :: A) B = ipG R [a] B + ipG R A B := by
  have := ipG_append_left R [a] A B
  simpa using this

theorem ipG_cons_right {α β : Type} (R : α → β → Bool) (A : List (Int × α)) (b : Int × β)
    (B : List (Int × β)) : ipG R A (b :: B) = ipG R A [b] + ipG R A B := by
  have := ipG_append_right R A [b] B
  simpa using this

theorem ipG_single_single (C C' : Int) (y y' : List Bool) :
    ipG eqB [(C, y)] [(C', y')] = if y = y' then C * C' else 0 := by
  simp [ipG, lsum, eqB]

theorem ipG_single_right (s : List (Int × List Bool)) (C : Int) (y : List Bool) :
    ipG eqB s [(C, y)] = C * coef s y := by
  have := ipG_scale_right eqB C s [((1 : Int), y)]
  simpa [coef] using this

theorem ipG_single_left (s : List (Int × List Bool)) (C : Int) (y : List Bool) :
    ipG eqB [(C, y)] s = C * coef s y := by
  rw [ipG_eqB_comm, ipG_single_right]

theorem coef_append (s s' : List (Int × List Bool)) (y : List Bool) :
    coef (s ++ s') y = coef s y + coef s' y := ipG_append_left _ _ _ _

theorem coef_single (C : Int) (y y' : List Bool) : coef [(C, y)] y' = if y = y' then C else 0 := by
  unfold coef
  rw [ipG_single_single]
  split <;> simp

theorem coef_cons (a : Int × List Bool) (s : List (Int × List Bool)) (y : List Bool) :
    coef (a :: s) y = coef [a] y + coef s y := ipG_cons_left _ _ _ _

theorem ipG_lift_same (b : Bool) (s s' : List (Int × List Bool)) :
    ipG eqB (lift b s) (lift b s') = ipG eqB s s' := by
  unfold lift
  refine ipG_map_map eqB eqB (fun y => b :: y) (fun y => b :: y) s s' (fun a _ c _ => ?_)
  unfold eqB
  exact decide_eq_decide.mpr ⟨fun h => (List.cons.inj h).2, fun h => by rw [h]⟩

theorem ipG_lift_diff (b b' : Bool) (hb : b ≠ b') (s s' : List (Int × List Bool)) :
    ipG eqB (lift b s) (lift b' s') = 0 := by
  unfold lift
  rw [ipG_map_map eqB (fun _ _ => false) (fun y => b :: y) (fun y => b' :: y) s s'
    (fun a _ c _ => by
      unfold eqB
      exact decide_eq_false (fun h => hb (List.cons.inj h).1)), ipG_false]

theorem coef_lift_same (b : Bool) (s : List (Int × List Bool)) (y : List Bool) :
    coef (lift b s) (b :: y) = coef s y := by
  have := ipG_lift_same b s [((1 : Int), y)]
  simpa [coef, lift] using this

theorem coef_lift_diff (b b' : Bool) (hb : b ≠ b') (s : List (Int × List Bool)) (y : List Bool) :
    coef (lift b s) (b' :: y) = 0 := by
  have := ipG_lift_diff b b' hb s [((1 : Int), y)]
  simpa [coef, lift] using this


theorem coef_cons' (C : Int) (y : List Bool) (s : List (Int × List Bool)) (y' : List Bool) :
    coef ((C, y) :: s) y' = (if y = y' then C else 0) + coef s y' := by
  rw [coef_cons, coef_single]

theorem coef_snoc (s : List (Int × List Bool)) (C : Int) (y y' : List Bool) :
    coef (s ++ [(C, y)]) y' = coef s y' + (if y = y' then C else 0) := by
  rw [coef_append, coef_single]

theorem ipG_snoc_snoc (s s' : List (Int × List Bool)) (C C' : Int) (y y' : List Bool) :
    ipG eqB (s ++ [(C, y)]) (s' ++ [(C', y')])
      = ipG eqB s s' + C' * coef s y' + C * coef s' y + (if y = y' then C * C' else 0) := by
  rw [ipG_append_left, ipG_append_right, ipG_append_right, ipG_single_single,
    ipG_single_right s C' y', ipG_single_left s' C y]
  omega

theorem ipG_cons_cons (s s' : List (Int × List Bool)) (C C' : Int) (y y' : List Bool) :
    ipG eqB ((C, y) :: s) ((C', y') :: s')
      = (if y = y' then C * C' else 0) + C * coef s' y + C' * coef s y' + ipG eqB s s' := by
  have e1 : (C, y) :: s = [(C, y)] ++ s := rfl
  have e2 : (C', y') :: s' = [(C', y')] ++ s' := rfl
  rw [e1, e2, ipG_append_left, ipG_append_right, ipG_append_right, ipG_single_single,
    ipG_single_left s' C y, ipG_single_right s C' y']
  omega

theorem ipG_snoc_cons (s s' : List (Int × List Bool)) (C C' : Int) (y y' : List Bool) :
    ipG eqB (s ++ [(C, y)]) ((C', y') :: s')
      = C' * coef s y' + ipG eqB s s' + (if y = y' then C * C' else 0) + C * coef s' y := by
  have e2 : (C', y') :: s' = [(C', y')] ++ s' := rfl
  rw [e2, ipG_append_left, ipG_append_right, ipG_append_right, ipG_single_single,
    ipG_single_right s C' y', ipG_single_left s' C y]
  omega

/-! ## Good columns and systems of marked columns -/

/-- `s` consists of `m` functionals of length `m`, its weights are `±1, ±2, ..., ±2^(m-1)` in
some order, and the digits `<y, x>` over the functionals `y` of `s` determine the run `x`. -/
def GoodCol (m : Nat) (s : List (Int × List Bool)) : Prop :=
  s.length = m ∧ (∀ a ∈ s, a.2.length = m)
    ∧ ((s.map Prod.fst).map Int.natAbs).Perm (pows m)
    ∧ (∀ x ∈ allBits m, ∀ x' ∈ allBits m,
        s.map (fun a => bdot a.2 x) = s.map (fun a => bdot a.2 x') → x = x')

/-- Every column is good and contains its marked functional; different columns are orthogonal
and have different marks. -/
def GoodSys (m : Nat) (P : List MCol) : Prop :=
  (∀ c ∈ P, GoodCol m c.1 ∧ ∃ w : Int, (w, c.2) ∈ c.1)
    ∧ P.Pairwise (fun c c' => ipG eqB c.1 c'.1 = 0 ∧ c.2 ≠ c'.2)

/-- Two systems are adjoint: the coefficient of the mark of `c'` in `c` is the coefficient of the
mark of `c` in `c'`. -/
def Adj (m : Nat) (P D : List MCol) : Prop :=
  GoodSys m P ∧ GoodSys m D ∧ ∀ c ∈ P, ∀ c' ∈ D, coef c.1 c'.2 = coef c'.1 c.2

/-- The column `c` with one more factor that it does not use, plus `C` times the contrast of its
mark with the new factor. -/
def up1 (C : Int) (c : MCol) : MCol := (lift false c.1 ++ [(C, true :: c.2)], false :: c.2)

/-- `C` times the contrast of the mark of `c`, plus the column `c` with the new factor added to
every functional. -/
def up2 (C : Int) (c : MCol) : MCol := ((C, false :: c.2) :: lift true c.1, true :: c.2)

/-- The columns for one more factor. -/
def stepG (C : Int) (P D : List MCol) : List MCol := P.map (up1 C) ++ D.map (up2 (-C))

theorem pows_succ (m : Nat) : pows (m + 1) = pows m ++ [2 ^ m] := by
  simp [pows, List.range_succ]

theorem map_fst_lift (b : Bool) (s : List (Int × List Bool)) :
    (lift b s).map Prod.fst = s.map Prod.fst := by
  simp [lift, List.map_map, Function.comp_def]

theorem digits_lift (b β : Bool) (s : List (Int × List Bool)) (y : List Bool) :
    (lift b s).map (fun a => bdot a.2 (β :: y)) = s.map (fun a => xor (b && β) (bdot a.2 y)) := by
  simp [lift, List.map_map, Function.comp_def, bdot]

theorem cons_mem_allBits (m : Nat) (x : List Bool) (hx : x ∈ allBits (m + 1)) :
    ∃ (β : Bool) (y : List Bool), x = β :: y ∧ y ∈ allBits m := by
  have hl := (mem_allBits _ _).mp hx
  cases x with
  | nil => simp at hl
  | cons β y => exact ⟨β, y, rfl, (mem_allBits _ _).mpr (by simpa using hl)⟩

theorem goodCol_up1 (m : Nat) (C : Int) (hC : C.natAbs = 2 ^ m) (c : MCol)
    (h : GoodCol m c.1) (hmem : ∃ w : Int, (w, c.2) ∈ c.1) : GoodCol (m + 1) (up1 C c).1 := by
  obtain ⟨hlen, hfun, hW, hinj⟩ := h
  obtain ⟨w, hw⟩ := hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [up1, lift, hlen]
  · intro a ha
    simp only [up1, lift, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · simp [hfun b hb]
    · simp [hfun _ hw]
  · show (((lift false c.1 ++ [(C, true :: c.2)]).map Prod.fst).map Int.natAbs).Perm (pows (m + 1))
    rw [List.map_append, map_fst_lift, List.map_append, pows_succ]
    simpa [hC] using hW.append_right [2 ^ m]
  · intro x hx x' hx' hmap
    obtain ⟨β, y, rfl, hy⟩ := cons_mem_allBits m x hx
    obtain ⟨β', y', rfl, hy'⟩ := cons_mem_allBits m x' hx'
    simp only [up1, List.map_append, digits_lift] at hmap
    have h2 := List.append_inj hmap (by simp)
    have e1 : y = y' := hinj y hy y' hy' (by simpa using h2.1)
    subst e1
    have h3 := h2.2
    simp [bdot] at h3
    rw [h3]

theorem goodCol_up2 (m : Nat) (C : Int) (hC : C.natAbs = 2 ^ m) (c : MCol)
    (h : GoodCol m c.1) (hmem : ∃ w : Int, (w, c.2) ∈ c.1) : GoodCol (m + 1) (up2 C c).1 := by
  obtain ⟨hlen, hfun, hW, hinj⟩ := h
  obtain ⟨w, hw⟩ := hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [up2, lift, hlen]
  · intro a ha
    simp only [up2, lift, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨b, hb, rfl⟩
    · simp [hfun _ hw]
    · simp [hfun b hb]
  · show ((((C, false :: c.2) :: lift true c.1).map Prod.fst).map Int.natAbs).Perm (pows (m + 1))
    rw [List.map_cons, map_fst_lift, List.map_cons, pows_succ, hC]
    exact (List.perm_append_singleton _ _).symm.trans (hW.append_right [2 ^ m])
  · intro x hx x' hx' hmap
    obtain ⟨β, y, rfl, hy⟩ := cons_mem_allBits m x hx
    obtain ⟨β', y', rfl, hy'⟩ := cons_mem_allBits m x' hx'
    simp only [up2, List.map_cons, digits_lift] at hmap
    have h1 := (List.cons.inj hmap).1
    have h2 := List.map_inj_left.mp (List.cons.inj hmap).2
    simp [bdot] at h1
    have h3 := h2 _ hw
    simp only [Bool.true_and] at h3
    rw [h1] at h3
    have e0 : β = β' := bool_cancel' _ _ _ h3
    subst e0
    have e1 : y = y' := hinj y hy y' hy' (List.map_inj_left.mpr (fun a ha => by
      have := h2 a ha
      simp only [Bool.true_and] at this
      cases β <;> simpa using this))
    rw [e1]


/-! ## The step -/

theorem cons_ne_of_ne (b : Bool) (r r' : List Bool) (h : r ≠ r') : b :: r ≠ b :: r' :=
  fun e => h (List.cons.inj e).2

theorem goodSys_step (m : Nat) (C : Int) (hC : C.natAbs = 2 ^ m) (P D : List MCol)
    (hP : GoodSys m P) (hD : GoodSys m D)
    (hadj : ∀ c ∈ P, ∀ c' ∈ D, coef c.1 c'.2 = coef c'.1 c.2) :
    GoodSys (m + 1) (stepG C P D) := by
  have hC' : (-C).natAbs = 2 ^ m := by rw [Int.natAbs_neg]; exact hC
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hg, w, hw⟩ := hP.1 c0 h0
      refine ⟨goodCol_up1 m C hC c0 hg ⟨w, hw⟩, w, ?_⟩
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(w, c0.2), hw, rfl⟩)
    · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hg, w, hw⟩ := hD.1 c0 h0
      refine ⟨goodCol_up2 m (-C) hC' c0 hg ⟨w, hw⟩, w, ?_⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(w, c0.2), hw, rfl⟩)
  · unfold stepG
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine hP.2.imp (fun {c c'} h => ⟨?_, cons_ne_of_ne _ _ _ h.2⟩)
      show ipG eqB (lift false c.1 ++ [(C, true :: c.2)]) (lift false c'.1 ++ [(C, true :: c'.2)]) = 0
      rw [ipG_snoc_snoc, ipG_lift_same, coef_lift_diff false true (by decide),
        coef_lift_diff false true (by decide), h.1, if_neg (cons_ne_of_ne _ _ _ h.2)]
      simp
    · rw [List.pairwise_map]
      refine hD.2.imp (fun {c c'} h => ⟨?_, cons_ne_of_ne _ _ _ h.2⟩)
      show ipG eqB ((-C, false :: c.2) :: lift true c.1) ((-C, false :: c'.2) :: lift true c'.1) = 0
      rw [ipG_cons_cons, ipG_lift_same, coef_lift_diff true false (by decide),
        coef_lift_diff true false (by decide), h.1, if_neg (cons_ne_of_ne _ _ _ h.2)]
      simp
    · intro a ha b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
      refine ⟨?_, fun e => by simp [up1, up2] at e⟩
      show ipG eqB (lift false c.1 ++ [(C, true :: c.2)]) ((-C, false :: d.2) :: lift true d.1) = 0
      rw [ipG_snoc_cons, ipG_lift_diff false true (by decide), coef_lift_same, coef_lift_same,
        hadj c hc d hd, if_neg (by simp)]
      simp only [Int.add_zero, Int.neg_mul]
      omega

theorem adj_step (m : Nat) (P D : List MCol) (h : Adj m P D) :
    Adj (m + 1) (stepG (2 ^ m) P D) (stepG (-(2 ^ m)) D P) := by
  obtain ⟨hP, hD, hadj⟩ := h
  have hC : ((2 : Int) ^ m).natAbs = 2 ^ m := by
    rw [Int.natAbs_pow]; rfl
  have hC' : (-(2 : Int) ^ m).natAbs = 2 ^ m := by rw [Int.natAbs_neg]; exact hC
  refine ⟨goodSys_step m _ hC P D hP hD hadj,
    goodSys_step m _ hC' D P hD hP (fun c hc c' hc' => (hadj c' hc' c hc).symm), ?_⟩
  intro X hX Y hY
  rcases List.mem_append.mp hX with hX | hX <;> rcases List.mem_append.mp hY with hY | hY
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hX
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hY
    show coef (lift false c.1 ++ [(_, true :: c.2)]) (false :: d.2)
      = coef (lift false d.1 ++ [(_, true :: d.2)]) (false :: c.2)
    rw [coef_snoc, coef_snoc, coef_lift_same, coef_lift_same,
      if_neg (by simp), if_neg (by simp), hadj c hc d hd]
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hX
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hY
    show coef (lift false c.1 ++ [(_, true :: c.2)]) (true :: c'.2)
      = coef ((_, false :: c'.2) :: lift true c'.1) (false :: c.2)
    rw [coef_snoc, coef_cons', coef_lift_diff false true (by decide),
      coef_lift_diff true false (by decide)]
    by_cases e : c.2 = c'.2
    · simp [e]
    · have e' : ¬ c'.2 = c.2 := fun h => e h.symm
      simp [e, e']
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hX
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hY
    show coef ((_, false :: d.2) :: lift true d.1) (false :: d'.2)
      = coef (lift false d'.1 ++ [(_, true :: d'.2)]) (true :: d.2)
    rw [coef_snoc, coef_cons', coef_lift_diff false true (by decide),
      coef_lift_diff true false (by decide)]
    by_cases e : d.2 = d'.2
    · simp [e]
    · have e' : ¬ d'.2 = d.2 := fun h => e h.symm
      simp [e, e']
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hX
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hY
    show coef ((_, false :: d.2) :: lift true d.1) (true :: c.2)
      = coef ((_, false :: c.2) :: lift true c.1) (true :: d.2)
    rw [coef_cons', coef_cons', coef_lift_same, coef_lift_same,
      if_neg (by simp), if_neg (by simp), hadj c hc d hd]

/-- `t` steps. -/
def iterPD : Nat → Nat → List MCol × List MCol → List MCol × List MCol
  | 0, _, PD => PD
  | t + 1, m, PD => iterPD t (m + 1) (stepG (2 ^ m) PD.1 PD.2, stepG (-(2 ^ m)) PD.2 PD.1)

theorem adj_iter : ∀ (t m : Nat) (P D : List MCol), Adj m P D →
    Adj (m + t) (iterPD t m (P, D)).1 (iterPD t m (P, D)).2
  | 0, _, _, _, h => h
  | t + 1, m, P, D, h => by
      have := adj_iter t (m + 1) _ _ (adj_step m P D h)
      have e : m + (t + 1) = m + 1 + t := by omega
      rw [e]
      exact this

theorem length_stepG (C : Int) (P D : List MCol) :
    (stepG C P D).length = P.length + D.length := by
  simp [stepG]

theorem length_iter : ∀ (t m K : Nat) (P D : List MCol), P.length = K → D.length = K →
    (iterPD t m (P, D)).1.length = 2 ^ t * K ∧ (iterPD t m (P, D)).2.length = 2 ^ t * K
  | 0, _, _, _, _, h1, h2 => by simp [iterPD, h1, h2]
  | t + 1, m, K, P, D, h1, h2 => by
      have := length_iter t (m + 1) (2 * K) (stepG (2 ^ m) P D) (stepG (-(2 ^ m)) D P)
        (by rw [length_stepG]; omega) (by rw [length_stepG]; omega)
      have e : 2 ^ (t + 1) * K = 2 ^ t * (2 * K) := by rw [Nat.pow_succ, Nat.mul_assoc]
      rw [e]
      exact this

/-- The columns of a good system form an orthogonal Latin hypercube. -/
theorem goodSys_isOLH (m K : Nat) (P : List MCol) (h : GoodSys m P) (hK : P.length = K) :
    IsOLH (2 ^ m) K (design m (P.map Prod.fst)) := by
  refine design_isOLH m K _ (by simp [hK]) ?_ ?_ ?_
  · intro s hs a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    exact (h.1 c hc).1.2.1 a ha
  · intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    obtain ⟨⟨hl, _, hW, hinj⟩, _⟩ := h.1 c hc
    exact latin_core m c.1 hl hW hinj
  · intro i j hi hj hij
    have hp := List.pairwise_iff_getElem.mp h.2
    simp only [List.getElem_map]
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact (hp i j (by simpa using hi) (by simpa using hj) h1).1
    · rw [ipG_eqB_comm]
      exact (hp j i (by simpa using hj) (by simpa using hi) h1).1

/-- **One more factor, `t` times.**  From an adjoint pair of systems with `m` factors and `K`
columns each, an orthogonal Latin hypercube with `2^(m+t)` runs and `2^t K` columns. -/
theorem adj_plus (m K t : Nat) (P D : List MCol) (h : Adj m P D) (hP : P.length = K)
    (hD : D.length = K) :
    ∃ rows : List (List Int), IsOLH (2 ^ (m + t)) (2 ^ t * K) rows :=
  ⟨_, goodSys_isOLH (m + t) (2 ^ t * K) _ (adj_iter t m P D h).1 (length_iter t m K P D hP hD).1⟩

/-! ## The rule as an adjoint pair -/

/-- The weights negated. -/
def negl (B : List (Int × Nat)) : List (Int × Nat) := B.map (fun b => (-1 * b.1, b.2))

/-- The positions reversed: `e ↦ h - 1 - e`. -/
def rv (h : Nat) (B : List (Int × Nat)) : List (Int × Nat) := B.map (fun b => (b.1, h - 1 - b.2))

/-- The columns of the rule for the weighted position lists `A` and `B`, with the functionals at the
positions `e1` (second half of the first kind of column) and `e2` (first half of the second kind)
marked. -/
def ruleSys (v : Nat → List Bool) (h κ Q : Nat) (A B : List (Int × Nat)) (e1 e2 : Nat) :
    List MCol :=
  (List.range Q).map (fun j => (spec v h κ A (negl B) j, true :: v (j + κ + e1)))
    ++ (List.range Q).map (fun j => (spec v h κ B A j, false :: v (j + (h - 1 - e2))))

theorem length_ruleSys (v : Nat → List Bool) (h κ Q : Nat) (A B : List (Int × Nat)) (e1 e2 : Nat) :
    (ruleSys v h κ Q A B e1 e2).length = 2 * Q := by
  simp [ruleSys]; omega

theorem map_fst_negl_abs (B : List (Int × Nat)) :
    ((negl B).map Prod.fst).map Int.natAbs = (B.map Prod.fst).map Int.natAbs := by
  simp only [negl, List.map_map]
  exact List.map_congr_left (fun a _ => by simp)

theorem mem_negl (B : List (Int × Nat)) (w : Int) (i : Nat) (h : (w, i) ∈ B) :
    (-1 * w, i) ∈ negl B := List.mem_map.mpr ⟨(w, i), h, rfl⟩

theorem ipG_negl_left {β : Type} (R : Nat → β → Bool) (B : List (Int × Nat)) (X : List (Int × β)) :
    ipG R (negl B) X = -1 * ipG R B X := ipG_scale_left R (-1) B X

theorem ipG_negl_right {α : Type} (R : α → Nat → Bool) (X : List (Int × α)) (B : List (Int × Nat)) :
    ipG R X (negl B) = -1 * ipG R X B := ipG_scale_right R (-1) X B

theorem goodCol_spec (h d : Nat) (hd : d + 1 = 2 * h)
    (v : Nat → List Bool) (κ : Nat) (U : List Bool → List Bool)
    (R1 : ∀ j : Nat, (v j).length = d)
    (R2 : ∀ j : Nat, j < d → v j = unitv d j)
    (R4 : ∀ j : Nat, vxor (v (κ + 1 + j)) (v (κ + j)) = v (h + j))
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (hinj : ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ')
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = d → bdot (v (j + 1)) ξ = bdot (v j) (U ξ))
    (A B : List (Int × Nat)) (hAl : A.length = h) (hBl : B.length = h)
    (hA : ∀ i : Nat, i < h → ∃ w : Int, (w, i) ∈ A)
    (hB : ∀ e : Nat, e < h → ∃ w : Int, (w, e) ∈ B)
    (hW : ((A.map Prod.fst ++ B.map Prod.fst).map Int.natAbs).Perm (pows (2 * h))) (j : Nat) :
    GoodCol (2 * h) (spec v h κ A B j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [spec, hAl, hBl]; omega
  · intro a ha
    rw [spec_fun_len d h κ v R1 A B j a ha]; omega
  · have e : (spec v h κ A B j).map Prod.fst = A.map Prod.fst ++ B.map Prod.fst := by
      simp [spec, List.map_map, Function.comp_def]
    rw [e]; exact hW
  · exact spec_inj h d hd v κ U R1 R2 R4 hU hinj hadj A B hA hB j


theorem mark_ne (Q : Nat) (v : Nat → List Bool) (R3 : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q)
    (b : Bool) (c j j' : Nat) (hj : j < Q) (hj' : j' < Q) (hne : j ≠ j') :
    b :: v (j + c) ≠ b :: v (j' + c) := by
  intro e
  have := (R3 _ _).mp (List.cons.inj e).2
  rw [add_mod_cancel_iff, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
  exact hne this

/-- The columns of the rule form a good system. -/
theorem goodSys_rule (h d Q : Nat) (hd : d + 1 = 2 * h)
    (v : Nat → List Bool) (κ : Nat) (U : List Bool → List Bool)
    (R1 : ∀ j : Nat, (v j).length = d)
    (R2 : ∀ j : Nat, j < d → v j = unitv d j)
    (R3 : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q)
    (R4 : ∀ j : Nat, vxor (v (κ + 1 + j)) (v (κ + j)) = v (h + j))
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (hinj : ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ')
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = d → bdot (v (j + 1)) ξ = bdot (v j) (U ξ))
    (A B : List (Int × Nat)) (hAl : A.length = h) (hBl : B.length = h)
    (hA : ∀ i : Nat, i < h → ∃ w : Int, (w, i) ∈ A)
    (hB : ∀ e : Nat, e < h → ∃ w : Int, (w, e) ∈ B)
    (hAm : ∀ a ∈ A, a.2 < h) (hBm : ∀ a ∈ B, a.2 < h)
    (hW : ((A.map Prod.fst ++ B.map Prod.fst).map Int.natAbs).Perm (pows (2 * h)))
    (hcorr : ∀ j j' : Nat, j < Q → j' < Q → j ≠ j' →
      ipG (cong Q j j') A A + ipG (cong Q j j') B B = 0)
    (e1 e2 : Nat) (he1 : e1 < h) (he2 : e2 < h) :
    GoodSys (2 * h) (ruleSys v h κ Q A B e1 e2) := by
  have hnA : ∀ i : Nat, i < h → ∃ w : Int, (w, i) ∈ negl B := fun i hi => by
    obtain ⟨w, hw⟩ := hB i hi
    exact ⟨_, mem_negl B w i hw⟩
  have hnl : (negl B).length = h := by simp [negl, hBl]
  have hnm : ∀ a ∈ negl B, a.2 < h := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hBm b hb
  have hW1 : ((A.map Prod.fst ++ (negl B).map Prod.fst).map Int.natAbs).Perm (pows (2 * h)) := by
    rw [List.map_append, map_fst_negl_abs, ← List.map_append]
    exact hW
  have hW2 : ((B.map Prod.fst ++ A.map Prod.fst).map Int.natAbs).Perm (pows (2 * h)) :=
    ((List.perm_append_comm).map _).trans hW
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      refine ⟨goodCol_spec h d hd v κ U R1 R2 R4 hU hinj hadj A (negl B) hAl hnl hA hnA hW1 j, ?_⟩
      obtain ⟨w, hw⟩ := hnA e1 he1
      exact ⟨w, List.mem_append_right _ (List.mem_map.mpr ⟨(w, e1), hw, rfl⟩)⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      refine ⟨goodCol_spec h d hd v κ U R1 R2 R4 hU hinj hadj B A hBl hAl hB hA hW2 j, ?_⟩
      obtain ⟨w, hw⟩ := hB e2 he2
      exact ⟨w, List.mem_append_left _ (List.mem_map.mpr ⟨(w, e2), hw, rfl⟩)⟩
  · unfold ruleSys
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {j j'} hj hj' hlt => ?_) List.pairwise_lt_range
      have hj := List.mem_range.mp hj
      have hj' := List.mem_range.mp hj'
      refine ⟨?_, ?_⟩
      · show ipG eqB (spec v h κ A (negl B) j) (spec v h κ A (negl B) j') = 0
        rw [ip_spec Q h κ v R3 _ _ _ _ hAm hAm, ipG_negl_left, ipG_negl_right]
        have := hcorr j j' hj hj' (by omega)
        omega
      · have e : ∀ i : Nat, i + κ + e1 = i + (κ + e1) := fun i => by omega
        show true :: v (j + κ + e1) ≠ true :: v (j' + κ + e1)
        rw [e, e]
        exact mark_ne Q v R3 true (κ + e1) j j' hj hj' (by omega)
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {j j'} hj hj' hlt => ?_) List.pairwise_lt_range
      have hj := List.mem_range.mp hj
      have hj' := List.mem_range.mp hj'
      refine ⟨?_, ?_⟩
      · show ipG eqB (spec v h κ B A j) (spec v h κ B A j') = 0
        rw [ip_spec Q h κ v R3 _ _ _ _ hBm hBm]
        have := hcorr j j' hj hj' (by omega)
        omega
      · exact mark_ne Q v R3 false (h - 1 - e2) j j' hj hj' (by omega)
    · intro a ha b hb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j', _, rfl⟩ := List.mem_map.mp hb
      refine ⟨?_, by simp⟩
      show ipG eqB (spec v h κ A (negl B) j) (spec v h κ B A j') = 0
      rw [ip_spec Q h κ v R3 _ _ _ _ hAm hBm, ipG_negl_left]
      omega

/-! ### Coefficients of the columns of the rule -/

theorem coef_map (g : Nat → List Bool) (A : List (Int × Nat)) (y : List Bool) :
    coef (A.map (fun a => (a.1, g a.2))) y
      = lsum (A.map (fun a => if g a.2 = y then a.1 else 0)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    show coef ((a.1, g a.2) :: A.map (fun a => (a.1, g a.2))) y = _
    rw [coef_cons', ih]
    rfl

theorem coef_spec_false (Q h κ : Nat) (v : Nat → List Bool)
    (R3 : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q) (A B : List (Int × Nat)) (j i : Nat) :
    coef (spec v h κ A B j) (false :: v i)
      = lsum (A.map (fun a => if (j + (h - 1 - a.2)) % Q = i % Q then a.1 else 0)) := by
  unfold spec
  rw [coef_append, coef_map (fun e => false :: v (j + (h - 1 - e))),
    coef_map (fun e => true :: v (j + κ + e))]
  have z : lsum (B.map (fun b => if true :: v (j + κ + b.2) = false :: v i then b.1 else 0)) = 0 := by
    rw [lsum_map_congr B _ (fun _ => 0) (fun b _ => by simp), lsum_map_zero]
  rw [z, Int.add_zero]
  exact lsum_map_congr A _ _ (fun a _ => by
    have : (false :: v (j + (h - 1 - a.2)) = false :: v i) ↔ (j + (h - 1 - a.2)) % Q = i % Q := by
      rw [← R3]; simp
    simp only [this])

theorem coef_spec_true (Q h κ : Nat) (v : Nat → List Bool)
    (R3 : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q) (A B : List (Int × Nat)) (j i : Nat) :
    coef (spec v h κ A B j) (true :: v i)
      = lsum (B.map (fun b => if (j + κ + b.2) % Q = i % Q then b.1 else 0)) := by
  unfold spec
  rw [coef_append, coef_map (fun e => false :: v (j + (h - 1 - e))),
    coef_map (fun e => true :: v (j + κ + e))]
  have z : lsum (A.map (fun a => if false :: v (j + (h - 1 - a.2)) = true :: v i then a.1 else 0))
      = 0 := by
    rw [lsum_map_congr A _ (fun _ => 0) (fun b _ => by simp), lsum_map_zero]
  rw [z, Int.zero_add]
  exact lsum_map_congr B _ _ (fun b _ => by
    have : (true :: v (j + κ + b.2) = true :: v i) ↔ (j + κ + b.2) % Q = i % Q := by
      rw [← R3]; simp
    simp only [this])

theorem mod_iff (Q a b a' b' c c' : Nat) (e1 : a + c = a' + c') (e2 : b + c = b' + c') :
    a % Q = b % Q ↔ a' % Q = b' % Q := by
  rw [← add_mod_cancel_iff Q a b c, e1, e2, add_mod_cancel_iff]


theorem ipG_rv (Q h j j' : Nat) (B : List (Int × Nat)) (hBm : ∀ a ∈ B, a.2 < h) :
    ipG (cong Q j j') (rv h B) (rv h B) = ipG (cong Q j' j) B B := by
  unfold rv
  rw [ipG_key_left (cong Q j j') (fun e => h - 1 - e),
    ipG_key_right (fun x y => cong Q j j' (h - 1 - x) y) (fun e => h - 1 - e)]
  refine ipG_congr _ _ _ _ (fun a ha b hb => ?_)
  have h1 := hBm a ha
  have h2 := hBm b hb
  unfold cong
  apply decide_eq_decide.mpr
  rw [eq_comm (a := (j' + a.2) % Q)]
  exact mod_iff Q _ _ _ _ (a.2 + b.2) (h - 1) (by omega) (by omega)

theorem ipG_cong_comm (Q j j' : Nat) (A : List (Int × Nat)) :
    ipG (cong Q j j') A A = ipG (cong Q j' j) A A := by
  rw [ipG_swap (cong Q j' j)]
  exact ipG_congr _ _ _ _ (fun a _ b _ => cong_symm Q j j' a.2 b.2)

/-- **The rule as an adjoint pair.**  The second system has the positions of `B` reversed. -/
theorem rule_adj (h d Q : Nat) (hh : 1 ≤ h) (hd : d + 1 = 2 * h)
    (v : Nat → List Bool) (κ : Nat) (U : List Bool → List Bool)
    (R1 : ∀ j : Nat, (v j).length = d)
    (R2 : ∀ j : Nat, j < d → v j = unitv d j)
    (R3 : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q)
    (R4 : ∀ j : Nat, vxor (v (κ + 1 + j)) (v (κ + j)) = v (h + j))
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (hinj : ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ')
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = d → bdot (v (j + 1)) ξ = bdot (v j) (U ξ))
    (A B : List (Int × Nat)) (hAl : A.length = h) (hBl : B.length = h)
    (hA : ∀ i : Nat, i < h → ∃ w : Int, (w, i) ∈ A)
    (hB : ∀ e : Nat, e < h → ∃ w : Int, (w, e) ∈ B)
    (hAm : ∀ a ∈ A, a.2 < h) (hBm : ∀ a ∈ B, a.2 < h)
    (hW : ((A.map Prod.fst ++ B.map Prod.fst).map Int.natAbs).Perm (pows (2 * h)))
    (hcorr : ∀ j j' : Nat, j < Q → j' < Q → j ≠ j' →
      ipG (cong Q j j') A A + ipG (cong Q j j') B B = 0) :
    Adj (2 * h) (ruleSys v h κ Q A B (h - 1) 0) (ruleSys v h κ Q A (rv h B) 0 (h - 1)) := by
  have hrl : (rv h B).length = h := by simp [rv, hBl]
  have hrB : ∀ e : Nat, e < h → ∃ w : Int, (w, e) ∈ rv h B := fun e he => by
    obtain ⟨w, hw⟩ := hB (h - 1 - e) (by omega)
    exact ⟨w, List.mem_map.mpr ⟨(w, h - 1 - e), hw, by
      show (w, h - 1 - (h - 1 - e)) = (w, e)
      have : h - 1 - (h - 1 - e) = e := by omega
      rw [this]⟩⟩
  have hrm : ∀ a ∈ rv h B, a.2 < h := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    show h - 1 - b.2 < h
    omega
  have hrW : ((A.map Prod.fst ++ (rv h B).map Prod.fst).map Int.natAbs).Perm (pows (2 * h)) := by
    have e : (rv h B).map Prod.fst = B.map Prod.fst := by
      simp [rv, List.map_map, Function.comp_def]
    rw [e]; exact hW
  have hrcorr : ∀ j j' : Nat, j < Q → j' < Q → j ≠ j' →
      ipG (cong Q j j') A A + ipG (cong Q j j') (rv h B) (rv h B) = 0 := by
    intro j j' hj hj' hne
    rw [ipG_rv Q h j j' B hBm, ipG_cong_comm Q j j' A]
    exact hcorr j' j hj' hj (fun e => hne e.symm)
  refine ⟨goodSys_rule h d Q hd v κ U R1 R2 R3 R4 hU hinj hadj A B hAl hBl hA hB hAm hBm hW hcorr
      (h - 1) 0 (by omega) (by omega),
    goodSys_rule h d Q hd v κ U R1 R2 R3 R4 hU hinj hadj A (rv h B) hAl hrl hA hrB hAm hrm hrW
      hrcorr 0 (h - 1) (by omega) (by omega), ?_⟩
  intro c hc c' hc'
  rcases List.mem_append.mp hc with hc | hc <;> rcases List.mem_append.mp hc' with hc' | hc'
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hc'
    show coef (spec v h κ A (negl B) j) (true :: v (j' + κ + 0))
      = coef (spec v h κ A (negl (rv h B)) j') (true :: v (j + κ + (h - 1)))
    rw [coef_spec_true Q h κ v R3, coef_spec_true Q h κ v R3]
    simp only [negl, rv, List.map_map]
    refine lsum_map_congr B _ _ (fun b hb => ?_)
    have hb' := hBm b hb
    have key : ((j + κ + b.2) % Q = (j' + κ + 0) % Q)
        ↔ ((j' + κ + (h - 1 - b.2)) % Q = (j + κ + (h - 1)) % Q) := by
      rw [eq_comm (a := (j' + κ + (h - 1 - b.2)) % Q)]
      exact mod_iff Q _ _ _ _ (h - 1 - b.2) 0 (by omega) (by omega)
    simp only [Function.comp_apply, key]
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hc'
    show coef (spec v h κ A (negl B) j) (false :: v (j' + (h - 1 - (h - 1))))
      = coef (spec v h κ (rv h B) A j') (true :: v (j + κ + (h - 1)))
    rw [coef_spec_false Q h κ v R3, coef_spec_true Q h κ v R3]
    refine lsum_map_congr A _ _ (fun a ha => ?_)
    have ha' := hAm a ha
    have key : ((j + (h - 1 - a.2)) % Q = (j' + (h - 1 - (h - 1))) % Q)
        ↔ ((j' + κ + a.2) % Q = (j + κ + (h - 1)) % Q) := by
      rw [eq_comm (a := (j' + κ + a.2) % Q)]
      exact mod_iff Q _ _ _ _ (κ + a.2) 0 (by omega) (by omega)
    simp only [key]
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hc'
    show coef (spec v h κ B A j) (true :: v (j' + κ + 0))
      = coef (spec v h κ A (negl (rv h B)) j') (false :: v (j + (h - 1 - 0)))
    rw [coef_spec_true Q h κ v R3, coef_spec_false Q h κ v R3]
    refine lsum_map_congr A _ _ (fun a ha => ?_)
    have ha' := hAm a ha
    have key : ((j + κ + a.2) % Q = (j' + κ + 0) % Q)
        ↔ ((j' + (h - 1 - a.2)) % Q = (j + (h - 1 - 0)) % Q) := by
      rw [eq_comm (a := (j' + (h - 1 - a.2)) % Q)]
      exact mod_iff Q _ _ _ _ (h - 1 - a.2) κ (by omega) (by omega)
    simp only [key]
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hc'
    show coef (spec v h κ B A j) (false :: v (j' + (h - 1 - (h - 1))))
      = coef (spec v h κ (rv h B) A j') (false :: v (j + (h - 1 - 0)))
    rw [coef_spec_false Q h κ v R3, coef_spec_false Q h κ v R3]
    simp only [rv, List.map_map]
    refine lsum_map_congr B _ _ (fun b hb => ?_)
    have hb' := hBm b hb
    have key : ((j + (h - 1 - b.2)) % Q = (j' + (h - 1 - (h - 1))) % Q)
        ↔ ((j' + (h - 1 - (h - 1 - b.2))) % Q = (j + (h - 1 - 0)) % Q) := by
      rw [eq_comm (a := (j' + (h - 1 - (h - 1 - b.2))) % Q)]
      exact mod_iff Q _ _ _ _ b.2 0 (by omega) (by omega)
    simp only [Function.comp_apply, key]


/-! ## The theorems -/

/-- **The rule with `t` more factors**, from the hypotheses of `rule_core`: an orthogonal Latin
hypercube with `2^(2h+t)` runs and `2^t · 2Q` columns. -/
theorem rule_plus_core (h d Q : Nat) (hh : 1 ≤ h) (hd : d + 1 = 2 * h) (hQ : Q + 1 = 2 ^ d)
    (p q : List Int) (hp : p.length = h) (hq : q.length = h)
    (hW1 : ((p ++ q).map Int.natAbs).Perm (pows (2 * h)))
    (hW2 : ∀ t : Nat, 1 ≤ t →
      ipG (lag t) (wl p 0) (wl p 0) + ipG (lag t) (wl q 0) (wl q 0) = 0)
    (v : Nat → List Bool) (κ : Nat) (U : List Bool → List Bool)
    (R1 : ∀ j : Nat, (v j).length = d)
    (R2 : ∀ j : Nat, j < d → v j = unitv d j)
    (R3 : ∀ a b : Nat, v a = v b ↔ a % Q = b % Q)
    (R4 : ∀ j : Nat, vxor (v (κ + 1 + j)) (v (κ + j)) = v (h + j))
    (hU : ∀ ξ : List Bool, ξ.length = d → (U ξ).length = d)
    (hinj : ∀ ξ ξ' : List Bool, ξ.length = d → ξ'.length = d → U ξ = U ξ' → ξ = ξ')
    (hadj : ∀ (j : Nat) (ξ : List Bool), ξ.length = d → bdot (v (j + 1)) ξ = bdot (v j) (U ξ))
    (t : Nat) :
    ∃ rows : List (List Int), IsOLH (2 ^ (2 * h + t)) (2 ^ t * (2 * Q)) rows := by
  have hhQ : h ≤ Q := by
    have h1 : h < 2 ^ h := Nat.lt_two_pow_self
    have h2 : 2 ^ h ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hP := rule_adj h d Q hh hd v κ U R1 R2 R3 R4 hU hinj hadj (wl p 0) (wl q 0)
    (by rw [length_wl]; exact hp) (by rw [length_wl]; exact hq)
    (fun i hi => mem_wl_pos p 0 i (by omega) (by omega))
    (fun e he => mem_wl_pos q 0 e (by omega) (by omega))
    (fun a ha => by have := mem_wl p 0 a ha; omega)
    (fun a ha => by have := mem_wl q 0 a ha; omega)
    (by rw [map_fst_wl, map_fst_wl]; exact hW1)
    (fun j j' hj hj' hne => same_zero' Q h hhQ p q hp hq hW2 j j' hj hj' hne)
  exact adj_plus (2 * h) (2 * Q) t _ _ hP (length_ruleSys _ _ _ _ _ _ _ _)
    (length_ruleSys _ _ _ _ _ _ _ _)

/-- **`2^(2^k + t)` runs and `2^(2^k + t) - 2^(t+1)` columns**, for every `k ≥ 1`, every `t` and all
field data `D : PrimData k`.  For `t = 0` this is `rule_general`. -/
theorem rule_plus (k t : Nat) (hk : 1 ≤ k) (D : PrimData k) :
    ∃ rows : List (List Int), IsOLH (2 ^ (2 ^ k + t)) (2 ^ (2 ^ k + t) - 2 ^ (t + 1)) rows := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r : Nat, k = r + 1 := ⟨k - 1, by omega⟩
    rw [Nat.pow_succ]; simp; omega
  have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have hd : (2 ^ k - 1) + 1 = 2 * 2 ^ (k - 1) := by omega
  have hX : 0 < 2 ^ (2 ^ k - 1) := Nat.two_pow_pos _
  have hQ : (2 ^ (2 ^ k - 1) - 1) + 1 = 2 ^ (2 ^ k - 1) := by omega
  have hw := weights_length (k - 1)
  have h1 := weights_abs (k - 1)
  have e0 : 2 ^ (k - 1 + 1) = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ]; omega
  rw [e0] at h1
  obtain ⟨rows, hrows⟩ := rule_plus_core (2 ^ (k - 1)) (2 ^ k - 1) (2 ^ (2 ^ k - 1) - 1) hpos hd hQ
    (weights (k - 1)).1 (weights (k - 1)).2 hw.1 hw.2 h1 (weights_corr (k - 1))
    D.v D.kappa D.U D.len_v D.unit_v D.v_eq_iff D.rec_v D.len_U D.inj_U D.adj_U t
  have e2 : 2 ^ t * (2 * (2 ^ (2 ^ k - 1) - 1)) = 2 ^ (2 ^ k + t) - 2 ^ (t + 1) := by
    have e3 : 2 ^ (2 ^ k + t) = 2 ^ t * (2 * 2 ^ (2 ^ k - 1)) := by
      have e4 : 2 ^ k + t = t + ((2 ^ k - 1) + 1) := by omega
      rw [e4, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (2 ^ k - 1)) 2]
    rw [e3, Nat.pow_succ, Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
  rw [← hpow, e2] at hrows
  exact ⟨rows, hrows⟩

/-! ## One factor: half as many columns as runs -/

/-- The single contrast of one factor, marked. -/
def sysOne : List MCol := [([((1 : Int), [true])], [true])]

theorem adj_one : Adj 1 sysOne sysOne := by
  have g : GoodSys 1 sysOne := by
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro c hc
    have e : c = ([((1 : Int), [true])], [true]) := by simpa [sysOne] using hc
    subst e
    refine ⟨⟨rfl, by decide, List.Perm.of_eq (by decide), by decide⟩, 1, by simp⟩
  refine ⟨g, g, ?_⟩
  intro c hc c' hc'
  have e : c = ([((1 : Int), [true])], [true]) := by simpa [sysOne] using hc
  have e' : c' = ([((1 : Int), [true])], [true]) := by simpa [sysOne] using hc'
  rw [e, e']

/-- **`2^(t+1)` runs and `2^t` columns**, from the same step applied to one factor. -/
theorem half_columns (t : Nat) :
    ∃ rows : List (List Int), IsOLH (2 ^ (1 + t)) (2 ^ t) rows := by
  have := adj_plus 1 1 t sysOne sysOne adj_one rfl rfl
  rwa [Nat.mul_one] at this

end OLH
