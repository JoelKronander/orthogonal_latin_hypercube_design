import Theorem3.Weights

/-!
# Proposition 2, first statement: a weighted sum of `m` independent contrasts has the levels

* `vals W`: the `2^m` values `Σ_i ± W_i`.  It is invariant (up to `List.Perm`) under permuting
  `W` and under changing signs, and `vals [1, 2, ..., 2^(m-1)]` is a rearrangement of `levels (2^m)`.
* `perm_map_of_inj`: an injective self-map of a duplicate-free list permutes it.
* `latin_core`: if the absolute values of the weights of `s` are `1, 2, ..., 2^(m-1)` in some
  order and the map `x ↦ (<y, x>)_{y ∈ s}` is injective on the bit vectors of length `m`, then the
  column `x ↦ colval s x` is a rearrangement of `levels (2^m)`.

Core Lean only.
-/
namespace OLH

/-- `Σ_i (-1)^(z_i) W_i`. -/
def wsum : List Int → List Bool → Int
  | a :: W, b :: z => (if b then -a else a) + wsum W z
  | _, _ => 0

theorem colval_eq_wsum : ∀ (s : List (Int × List Bool)) (x : List Bool),
    colval s x = wsum (s.map Prod.fst) (s.map (fun a => bdot a.2 x))
  | [], x => rfl
  | a :: s, x => by
      have ih := colval_eq_wsum s x
      unfold colval at ih ⊢
      simp only [List.map_cons, lsum, wsum]
      rw [ih]
      simp only [chi]
      cases bdot a.2 x <;> simp

/-- The list of the `2^m` signed sums of `W`. -/
def vals : List Int → List Int
  | [] => [0]
  | a :: W => (vals W).map (fun v => a + v) ++ (vals W).map (fun v => -a + v)

theorem map_wsum_allBits : ∀ W : List Int, (allBits W.length).map (wsum W) = vals W
  | [] => rfl
  | a :: W => by
      simp only [List.length_cons, allBits, List.map_append, List.map_map, vals,
        ← map_wsum_allBits W]
      congr 1 <;> exact List.map_congr_left (fun z _ => by simp [wsum])

theorem vals_perm {W W' : List Int} (h : W.Perm W') : (vals W).Perm (vals W') := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons a _ ih => exact List.Perm.append (ih.map _) (ih.map _)
  | swap a b l =>
      have key : ∀ (x y : Int) (V : List Int),
          (V.map (fun v => x + v)).map (fun v => y + v)
            = (V.map (fun v => y + v)).map (fun v => x + v) := by
        intro x y V
        rw [List.map_map, List.map_map]
        exact List.map_congr_left (fun v _ => by simp only [Function.comp]; omega)
      simp only [vals, List.map_append]
      rw [key a b, key (-a) b, key a (-b), key (-a) (-b), List.perm_iff_count]
      intro c
      simp only [List.count_append]
      omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem vals_neg (a : Int) (W : List Int) : (vals (-a :: W)).Perm (vals (a :: W)) := by
  simp only [vals, Int.neg_neg]
  exact List.perm_append_comm

theorem vals_abs : ∀ W : List Int, (vals W).Perm (vals (W.map (fun a => (a.natAbs : Int))))
  | [] => List.Perm.refl _
  | a :: W => by
      have ih := vals_abs W
      have h1 : (vals (a :: W)).Perm (vals (a :: W.map (fun a => (a.natAbs : Int)))) :=
        List.Perm.append (ih.map _) (ih.map _)
      refine h1.trans ?_
      simp only [List.map_cons]
      have h := Int.natAbs_eq a
      generalize a.natAbs = n at h ⊢
      rcases h with h | h
      · subst h; exact List.Perm.refl _
      · subst h; exact vals_neg _ _

theorem levels_double (N : Nat) :
    levels (N + N) = (levels N).map (fun v => -(N : Int) + v) ++ (levels N).map (fun v => (N : Int) + v) := by
  unfold levels
  rw [List.range_add, List.map_append, List.map_map, List.map_map, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro i _ <;> simp only [Function.comp] <;> omega

theorem vals_pows : ∀ m : Nat, (vals ((pows m).map (fun (n : Nat) => (n : Int)))).Perm (levels (2 ^ m))
  | 0 => List.Perm.of_eq (by decide)
  | m + 1 => by
      have ih := vals_pows m
      have hp : (pows (m + 1)).Perm (2 ^ m :: pows m) := by
        unfold pows
        rw [List.range_succ, List.map_append]
        exact List.perm_append_comm
      refine (vals_perm (hp.map (fun (n : Nat) => (n : Int)))).trans ?_
      simp only [List.map_cons, vals]
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      rw [h2, levels_double]
      exact (List.Perm.append (ih.map _) (ih.map _)).trans List.perm_append_comm

/-! ## Injective self-maps of a duplicate-free list -/

theorem subset_of_nodup_length {α : Type} [DecidableEq α] : ∀ (l₁ l₂ : List α), l₁.Nodup →
    (∀ a ∈ l₁, a ∈ l₂) → l₂.length ≤ l₁.length → ∀ b ∈ l₂, b ∈ l₁
  | [], l₂, _, _, hlen, b, hb => by
      cases l₂ with
      | nil => exact hb
      | cons _ _ => simp at hlen
  | a :: l, l₂, hnd, hsub, hlen, b, hb => by
      have hnd' := List.nodup_cons.mp hnd
      have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
      have hlen' : (l₂.erase a).length ≤ l.length := by
        rw [List.length_erase_of_mem ha]; simp at hlen; omega
      have hsub' : ∀ x ∈ l, x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h => hnd'.1 (by rw [← h]; exact hx))).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have ih := subset_of_nodup_length l (l₂.erase a) hnd'.2 hsub' hlen'
      by_cases hba : b = a
      · subst hba; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih b ((List.mem_erase_of_ne hba).mpr hb))

theorem nodup_map_of_inj {α β : Type} (f : α → β) (l : List α) (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  unfold List.Nodup at hnd ⊢
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb hne hfe => hne (hinj _ ha _ hb hfe)) hnd

/-- An injective map of a duplicate-free list into itself permutes it. -/
theorem perm_map_of_inj {α : Type} [DecidableEq α] (L : List α) (f : α → α) (hnd : L.Nodup)
    (hmem : ∀ x ∈ L, f x ∈ L) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Perm L := by
  have hnd' := nodup_map_of_inj f L hnd hinj
  have hsub : ∀ a ∈ L.map f, a ∈ L := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hmem x hx
  have hsup := subset_of_nodup_length (L.map f) L hnd' hsub (by simp)
  rw [List.perm_iff_count]
  intro a
  rw [hnd'.count, hnd.count]
  by_cases h : a ∈ L
  · rw [ite_eq_left h, ite_eq_left (hsup a h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hsub a h'))]

theorem nodup_allBits : ∀ n : Nat, (allBits n).Nodup
  | 0 => by simp [allBits]
  | n + 1 => by
      simp only [allBits]
      rw [List.nodup_append]
      refine ⟨nodup_map_of_inj _ _ (nodup_allBits n) (fun x _ y _ h => (List.cons.inj h).2),
        nodup_map_of_inj _ _ (nodup_allBits n) (fun x _ y _ h => (List.cons.inj h).2), ?_⟩
      intro a ha b hb hab
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      simp at hab

/-- The Latin property of one column. -/
theorem latin_core (m : Nat) (s : List (Int × List Bool)) (hlen : s.length = m)
    (hW : ((s.map Prod.fst).map Int.natAbs).Perm (pows m))
    (hinj : ∀ x ∈ allBits m, ∀ x' ∈ allBits m,
      s.map (fun a => bdot a.2 x) = s.map (fun a => bdot a.2 x') → x = x') :
    ((allBits m).map (colval s)).Perm (levels (2 ^ m)) := by
  have e : (allBits m).map (colval s)
      = ((allBits m).map (fun x => s.map (fun a => bdot a.2 x))).map (wsum (s.map Prod.fst)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun x _ => colval_eq_wsum s x)
  rw [e]
  have hp : ((allBits m).map (fun x => s.map (fun a => bdot a.2 x))).Perm (allBits m) :=
    perm_map_of_inj (allBits m) _ (nodup_allBits m)
      (fun x _ => (mem_allBits m _).mpr (by simp [hlen])) hinj
  refine (hp.map _).trans ?_
  have hl : (s.map Prod.fst).length = m := by simp [hlen]
  have hv := map_wsum_allBits (s.map Prod.fst)
  rw [hl] at hv
  rw [hv]
  refine (vals_abs _).trans ?_
  have e2 : (s.map Prod.fst).map (fun a => (a.natAbs : Int))
      = ((s.map Prod.fst).map Int.natAbs).map (fun (n : Nat) => (n : Int)) := by
    simp only [List.map_map]; rfl
  rw [e2]
  exact (vals_perm (hW.map _)).trans (vals_pows m)

end OLH
