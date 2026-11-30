import Doubling
import RulePlus
/-!
# The rule satisfies the hypotheses of the doubling step

`Doubling.lean` states the step for columns given as functions on the runs.  Here the columns of
`RulePlus.lean` (weighted sums of contrasts with a marked functional) are written in that form:
the column of signs of a column is the contrast of its mark.  An adjoint pair in the sense of
`RulePlus.lean` then satisfies the hypotheses of the doubling step (`adjF_of_adj`), and the rule
with `t` more factors follows from `doubling` (`rule_doubling`).

Core Lean 4 only.
-/
namespace OLH

/-! ## Runs by number -/

/-- Run number `i` as a vector of bits: the `i`-th element of `allBits m`. -/
def bitsOf (m i : Nat) : List Bool := (allBits m).getD i []

theorem range_map_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  simp [List.getD_eq_getElem?_getD, h2]

theorem map_bitsOf {β : Type} (m : Nat) (g : List Bool → β) :
    (List.range (2 ^ m)).map (fun i => g (bitsOf m i)) = (allBits m).map g := by
  have h := range_map_getD (allBits m) []
  rw [length_allBits] at h
  have e : (List.range (2 ^ m)).map (fun i => g (bitsOf m i))
      = ((List.range (2 ^ m)).map (fun i => (allBits m).getD i [])).map g := by
    rw [List.map_map]; rfl
  rw [e, h]

theorem bitsOf_mem (m i : Nat) (hi : i < 2 ^ m) : bitsOf m i ∈ allBits m := by
  have h : i < (allBits m).length := by rw [length_allBits]; exact hi
  unfold bitsOf
  simp [List.getD_eq_getElem?_getD, h]

theorem dotF_bits (m : Nat) (f g : List Bool → Int) :
    dotF (2 ^ m) (fun i => f (bitsOf m i)) (fun i => g (bitsOf m i))
      = dot ((allBits m).map f) ((allBits m).map g) := by
  rw [dot_map, ← map_bitsOf m (fun x => f x * g x)]
  rfl

theorem colval_single (r x : List Bool) : colval [((1 : Int), r)] x = chi r x := by
  simp [colval, lsum]

theorem dotF_colval (m : Nat) (s s' : List (Int × List Bool))
    (hs : ∀ a ∈ s, a.2.length = m) (hs' : ∀ b ∈ s', b.2.length = m) :
    dotF (2 ^ m) (fun i => colval s (bitsOf m i)) (fun i => colval s' (bitsOf m i))
      = (2 : Int) ^ m * ipG eqB s s' := by
  rw [dotF_bits, dot_colval m s s' hs hs']

theorem single_len (m : Nat) (r : List Bool) (h : r.length = m) :
    ∀ a ∈ [((1 : Int), r)], a.2.length = m := by
  intro a ha
  have e : a = ((1 : Int), r) := by simpa using ha
  rw [e]; exact h

/-! ## Levels and signed sums -/

theorem isLevel_of_mem_levels (N : Nat) (v : Int) (h : v ∈ levels N) : IsLevel N v := by
  unfold levels at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  unfold IsLevel
  omega

theorem nodup_levels (N : Nat) : (levels N).Nodup := by
  unfold levels
  exact nodup_map_of_inj _ _ List.nodup_range (fun x _ y _ h => by omega)

theorem inj_of_nodup_map {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: l, h, a, ha, b, hb, hab => by
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨b, hb', hab.symm⟩) h.1
      · exact absurd (List.mem_map.mpr ⟨a, ha', hab⟩) h.1
      · exact inj_of_nodup_map f l h.2 a ha' b hb' hab

theorem latinF_of_perm (N : Nat) (F : Nat → Int)
    (h : ((List.range N).map F).Perm (levels N)) : LatinF N F := by
  refine ⟨fun i hi => isLevel_of_mem_levels N _
    (h.subset (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)), ?_⟩
  have hnd : ((List.range N).map F).Nodup := h.nodup_iff.mpr (nodup_levels N)
  exact fun i hi j hj e =>
    inj_of_nodup_map F _ hnd i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) e

theorem wsum_not : ∀ (W : List Int) (z : List Bool), wsum W (z.map not) = - wsum W z
  | [], z => by cases z <;> simp [wsum]
  | _ :: _, [] => by simp [wsum]
  | a :: W, b :: z => by
      simp only [List.map_cons, wsum, wsum_not W z]
      cases b <;> simp <;> omega

theorem wsum_perm (m : Nat) (W : List Int) (hl : W.length = m)
    (hW : (W.map Int.natAbs).Perm (pows m)) :
    ((allBits m).map (wsum W)).Perm (levels (2 ^ m)) := by
  have hv := map_wsum_allBits W
  rw [hl] at hv
  rw [hv]
  refine (vals_abs _).trans ?_
  have e2 : W.map (fun a => (a.natAbs : Int))
      = (W.map Int.natAbs).map (fun (n : Nat) => (n : Int)) := by
    simp only [List.map_map]; rfl
  rw [e2]
  exact (vals_perm (hW.map _)).trans (vals_pows m)

/-- The contrast of a functional of a good column splits the column: two runs on which the
contrast agrees never carry opposite entries. -/
theorem splits_of_mark (m : Nat) (s : List (Int × List Bool)) (r : List Bool) (hg : GoodCol m s)
    (hr : ∃ w : Int, (w, r) ∈ s) (x x' : List Bool) (hchi : chi r x = chi r x') :
    colval s x + colval s x' ≠ 0 := by
  obtain ⟨hlen, _, hW, _⟩ := hg
  obtain ⟨w, hw⟩ := hr
  intro h0
  rw [colval_eq_wsum, colval_eq_wsum] at h0
  have hz : wsum (s.map Prod.fst) (s.map (fun a => bdot a.2 x'))
      = wsum (s.map Prod.fst) ((s.map (fun a => bdot a.2 x)).map not) := by
    rw [wsum_not]; omega
  have hnd : ((allBits m).map (wsum (s.map Prod.fst))).Nodup :=
    (wsum_perm m _ (by simp [hlen]) hW).nodup_iff.mpr (nodup_levels _)
  have e := inj_of_nodup_map _ _ hnd _ ((mem_allBits m _).mpr (by simp [hlen])) _
    ((mem_allBits m _).mpr (by simp [hlen])) hz
  rw [List.map_map] at e
  have hb : bdot r x' = !bdot r x := List.map_inj_left.mp e (w, r) hw
  unfold chi at hchi
  rw [hb] at hchi
  generalize bdot r x = b at hchi
  cases b <;> simp at hchi

/-! ## From contrasts to column functions -/

/-- A marked column as a column function, with the contrast of its mark as column of signs. -/
def toF (m : Nat) (c : MCol) : SCol :=
  (fun i => colval c.1 (bitsOf m i), fun i => colval [((1 : Int), c.2)] (bitsOf m i))

theorem goodF_of_goodSys (m : Nat) (P : List MCol) (h : GoodSys m P) :
    GoodF (2 ^ m) (P.map (toF m)) := by
  refine ⟨?_, ?_⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hg, hr⟩ := h.1 c hc
    refine ⟨?_, ?_, ?_⟩
    · apply latinF_of_perm
      show ((List.range (2 ^ m)).map (fun i => colval c.1 (bitsOf m i))).Perm (levels (2 ^ m))
      rw [map_bitsOf m (colval c.1)]
      exact latin_core m c.1 hg.1 hg.2.2.1 hg.2.2.2
    · intro i _
      show colval [((1 : Int), c.2)] (bitsOf m i) = 1 ∨ colval [((1 : Int), c.2)] (bitsOf m i) = -1
      rw [colval_single]
      unfold chi
      split <;> simp
    · intro i _ j _ hs
      have hs' : chi c.2 (bitsOf m i) = chi c.2 (bitsOf m j) := by
        rw [← colval_single, ← colval_single]; exact hs
      exact splits_of_mark m c.1 c.2 hg hr _ _ hs'
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {c c'} hc hc' hh => ?_) h.2
    obtain ⟨hg, w, hw⟩ := h.1 c hc
    obtain ⟨hg', w', hw'⟩ := h.1 c' hc'
    have hl : c.2.length = m := hg.2.1 _ hw
    have hl' : c'.2.length = m := hg'.2.1 _ hw'
    refine ⟨?_, ?_⟩
    · show dotF (2 ^ m) (fun i => colval c.1 (bitsOf m i)) (fun i => colval c'.1 (bitsOf m i)) = 0
      rw [dotF_colval m _ _ hg.2.1 hg'.2.1, hh.1]
      simp
    · show dotF (2 ^ m) (fun i => colval [((1 : Int), c.2)] (bitsOf m i))
        (fun i => colval [((1 : Int), c'.2)] (bitsOf m i)) = 0
      rw [dotF_colval m _ _ (single_len m _ hl) (single_len m _ hl'), ipG_single_single,
        if_neg hh.2]
      simp

/-- **An adjoint pair of systems of contrasts satisfies the hypotheses of the doubling step.** -/
theorem adjF_of_adj (m : Nat) (P D : List MCol) (h : Adj m P D) :
    AdjF (2 ^ m) (P.map (toF m)) (D.map (toF m)) := by
  obtain ⟨hP, hD, hadj⟩ := h
  refine ⟨goodF_of_goodSys m P hP, goodF_of_goodSys m D hD, ?_⟩
  intro c' hc' d' hd'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  obtain ⟨hg, w, hw⟩ := hP.1 c hc
  obtain ⟨hg', w', hw'⟩ := hD.1 d hd
  show dotF (2 ^ m) (fun i => colval c.1 (bitsOf m i))
      (fun i => colval [((1 : Int), d.2)] (bitsOf m i))
    = dotF (2 ^ m) (fun i => colval [((1 : Int), c.2)] (bitsOf m i))
      (fun i => colval d.1 (bitsOf m i))
  rw [dotF_colval m _ _ hg.2.1 (single_len m _ (hg'.2.1 _ hw')),
    dotF_colval m _ _ (single_len m _ (hg.2.1 _ hw)) hg'.2.1, ipG_single_right, ipG_single_left,
    Int.one_mul, Int.one_mul, hadj c hc d hd]

/-! ## The rule -/

/-- The adjoint pair of the rule for the field data `D`. -/
theorem rule_adj_prim (k : Nat) (hk : 1 ≤ k) (D : PrimData k) :
    ∃ P Dd : List MCol, Adj (2 ^ k) P Dd ∧ P.length = 2 ^ (2 ^ k) - 2
      ∧ Dd.length = 2 ^ (2 ^ k) - 2 := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r : Nat, k = r + 1 := ⟨k - 1, by omega⟩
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
  exact ⟨_, _, hA, by rw [length_ruleSys, e2], by rw [length_ruleSys, e2]⟩

/-- **The rule with `t` more factors, by the doubling step.**  The columns of the rule, the columns
of the rule with the second weight sequence reversed, and the contrasts of their marks satisfy the
hypotheses of `doubling`; so there is an orthogonal Latin hypercube with `2^(2^k + t)` runs and
`2^(2^k + t) - 2^(t+1)` columns. -/
theorem rule_doubling (k t : Nat) (hk : 1 ≤ k) (D : PrimData k) :
    ∃ rows : List (List Int), IsOLH (2 ^ (2 ^ k + t)) (2 ^ (2 ^ k + t) - 2 ^ (t + 1)) rows := by
  obtain ⟨P, Dd, hA, hP, hD⟩ := rule_adj_prim k hk D
  obtain ⟨rows, hrows⟩ := doubling (2 ^ (2 ^ k)) (2 ^ (2 ^ k) - 2) t _ _
    (adjF_of_adj (2 ^ k) P Dd hA) (by simp [hP]) (by simp [hD])
  have e1 : 2 ^ t * 2 ^ (2 ^ k) = 2 ^ (2 ^ k + t) := by rw [Nat.pow_add, Nat.mul_comm]
  have e2 : 2 ^ t * (2 ^ (2 ^ k) - 2) = 2 ^ (2 ^ k + t) - 2 ^ (t + 1) := by
    rw [Nat.mul_sub, e1, Nat.pow_succ]
  rw [e1, e2] at hrows
  exact ⟨rows, hrows⟩

end OLH
