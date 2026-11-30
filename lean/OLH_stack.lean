import OLH_product

/-!
# Stacking for every c (Proposition 1 of the paper)

For every `c ≥ 1` and `k ≤ 2^c`, an orthogonal Latin hypercube with `n` runs and `k` columns gives one with
`n + 2^(c+1)` runs and `k` columns (`stack_pow`).

The block that is stacked has `2^c` rows and columns and the entries `S i j * (U i j + n)`: `S` is a matrix
of signs and every column of `U` is a rearrangement of `1, 3, …, 2^(c+1) - 1`.  The design, the block and
its negative together have the levels for `n + 2^(c+1)` runs.  The matrices are built by doubling
(`dS`, `dU`, `dJ`), and two properties are carried along (`StackBlock`): the columns of the block are
orthogonal for every `n`, and `Sᵀ J (S ∘ U)` is symmetric.

Core Lean only.
-/

namespace OLH

/-- A sum over `0, …, 2u-1`, from the sums of its two halves. -/
theorem sumTo_two (u : Nat) (f g h : Nat → Int) (a b : Int)
    (hpt : ∀ i, i < u → f i + f (u + i) = a * g i + b * h i) :
    sumTo (u + u) f = a * sumTo u g + b * sumTo u h := by
  rw [sumTo_add, ← sumTo_lin]
  have h1 := sumTo_lin u f (fun i => f (u + i)) 1 1
  simp only [Int.one_mul] at h1
  rw [← h1]
  exact sumTo_congr hpt

/-- The data of a block of order `u` that can be stacked. -/
structure StackBlock (u : Nat) (S U : Nat → Nat → Int) (J : Nat → Int) : Prop where
  sgn : ∀ i, i < u → ∀ j, j < u → S i j = 1 ∨ S i j = -1
  jsg : ∀ i, i < u → J i = 1 ∨ J i = -1
  lat : ∀ j, j < u → ((List.range u).map (fun i : Nat => U i j)).Perm
      ((List.range u).map (fun i : Nat => 2 * (i : Int) + 1))
  orth : ∀ (n : Int) (j₁ j₂ : Nat), j₁ < u → j₂ < u → j₁ ≠ j₂ →
      sumTo u (fun i => (S i j₁ * (U i j₁ + n)) * (S i j₂ * (U i j₂ + n))) = 0
  symm : ∀ (j₁ j₂ : Nat), j₁ < u → j₂ < u →
      sumTo u (fun i => S i j₁ * J i * (S i j₂ * U i j₂))
        = sumTo u (fun i => S i j₂ * J i * (S i j₁ * U i j₁))

/-! ## Doubling -/

def dS (u : Nat) (S : Nat → Nat → Int) (J : Nat → Int) (i j : Nat) : Int :=
  if i < u then (if j < u then S i j else -(J i * S i (j - u)))
  else (if j < u then S (i - u) j else J (i - u) * S (i - u) (j - u))

def dU (u : Nat) (U : Nat → Nat → Int) (i j : Nat) : Int :=
  if i < u then (if j < u then U i j else U i (j - u) + 2 * (u : Int))
  else (if j < u then U (i - u) j + 2 * (u : Int) else U (i - u) (j - u))

def dJ (u : Nat) (i : Nat) : Int := if i < u then -1 else 1

section entries
variable {u : Nat} {S U : Nat → Nat → Int} {J : Nat → Int} {i j : Nat}

theorem dS_tl (hi : i < u) (hj : j < u) : dS u S J i j = S i j := by simp [dS, hi, hj]
theorem dS_tr (hi : i < u) : dS u S J i (u + j) = -(J i * S i j) := by
  have h : ¬ u + j < u := by omega
  simp [dS, hi, h]
theorem dS_bl (hj : j < u) : dS u S J (u + i) j = S i j := by
  have h : ¬ u + i < u := by omega
  simp [dS, hj, h]
theorem dS_br : dS u S J (u + i) (u + j) = J i * S i j := by
  have h : ¬ u + i < u := by omega
  have h' : ¬ u + j < u := by omega
  simp [dS, h, h']
theorem dU_tl (hi : i < u) (hj : j < u) : dU u U i j = U i j := by simp [dU, hi, hj]
theorem dU_tr (hi : i < u) : dU u U i (u + j) = U i j + 2 * (u : Int) := by
  have h : ¬ u + j < u := by omega
  simp [dU, hi, h]
theorem dU_bl (hj : j < u) : dU u U (u + i) j = U i j + 2 * (u : Int) := by
  have h : ¬ u + i < u := by omega
  simp [dU, hj, h]
theorem dU_br : dU u U (u + i) (u + j) = U i j := by
  have h : ¬ u + i < u := by omega
  have h' : ¬ u + j < u := by omega
  simp [dU, h, h']
theorem dJ_top (hi : i < u) : dJ u i = -1 := by simp [dJ, hi]
theorem dJ_bot : dJ u (u + i) = 1 := by
  have h : ¬ u + i < u := by omega
  simp [dJ, h]

end entries

theorem map_range_two {β : Type} (u : Nat) (f : Nat → β) :
    (List.range (u + u)).map f = (List.range u).map f ++ (List.range u).map (fun i => f (u + i)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem odd_two (u : Nat) :
    (List.range (u + u)).map (fun i : Nat => 2 * (i : Int) + 1)
      = (List.range u).map (fun i : Nat => 2 * (i : Int) + 1)
        ++ ((List.range u).map (fun i : Nat => 2 * (i : Int) + 1)).map (fun x => x + 2 * (u : Int)) := by
  rw [map_range_two, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  push_cast
  omega

section double
variable {u : Nat} {S U : Nat → Nat → Int} {J : Nat → Int}

/-- Columns `a < u` and `u + b` of the doubled block are orthogonal. -/
theorem double_orth_LR (h : StackBlock u S U J) (n : Int) {a b : Nat} (ha : a < u) (hb : b < u) :
    sumTo (u + u) (fun i => (dS u S J i a * (dU u U i a + n)) * (dS u S J i (u + b) * (dU u U i (u + b) + n)))
      = 0 := by
  rw [sumTo_two u _ (fun i => S i a * J i * (S i b * U i b)) (fun i => S i b * J i * (S i a * U i a))
    (2 * (u : Int)) (-(2 * (u : Int)))]
  · rw [h.symm a b ha hb]; grind
  · intro i hi
    simp only [dS_tl hi ha, dS_tr hi, dS_bl ha, dS_br, dU_tl hi ha, dU_tr hi, dU_bl ha, dU_br]
    grind

theorem double_M_LL (a b : Nat) (ha : a < u) (hb : b < u) :
    sumTo (u + u) (fun i => dS u S J i a * dJ u i * (dS u S J i b * dU u U i b))
      = 2 * (u : Int) * sumTo u (fun i => S i a * S i b) := by
  rw [sumTo_two u _ (fun i => S i a * S i b) (fun _ => 0) (2 * (u : Int)) 0]
  · simp
  · intro i hi
    simp only [dS_tl hi ha, dS_tl hi hb, dS_bl ha, dS_bl hb, dU_tl hi hb, dU_bl hb, dJ_top hi, dJ_bot]
    grind

theorem double_M_RR (h : StackBlock u S U J) (a b : Nat) :
    sumTo (u + u) (fun i => dS u S J i (u + a) * dJ u i * (dS u S J i (u + b) * dU u U i (u + b)))
      = -(2 * (u : Int)) * sumTo u (fun i => S i a * S i b) := by
  rw [sumTo_two u _ (fun i => S i a * S i b) (fun _ => 0) (-(2 * (u : Int))) 0]
  · simp
  · intro i hi
    simp only [dS_tr hi, dS_br, dU_tr hi, dU_br, dJ_top hi, dJ_bot]
    rcases h.jsg i hi with hJ | hJ <;> rw [hJ] <;> grind

theorem double_M_LR (a b : Nat) (ha : a < u) :
    sumTo (u + u) (fun i => dS u S J i a * dJ u i * (dS u S J i (u + b) * dU u U i (u + b)))
      = 2 * sumTo u (fun i => S i a * J i * (S i b * U i b))
        + 2 * (u : Int) * sumTo u (fun i => S i a * J i * S i b) := by
  rw [sumTo_two u _ (fun i => S i a * J i * (S i b * U i b)) (fun i => S i a * J i * S i b) 2 (2 * (u : Int))]
  intro i hi
  simp only [dS_tl hi ha, dS_tr hi, dS_bl ha, dS_br, dU_tr hi, dU_br, dJ_top hi, dJ_bot]
  grind

theorem double_M_RL (a b : Nat) (hb : b < u) :
    sumTo (u + u) (fun i => dS u S J i (u + a) * dJ u i * (dS u S J i b * dU u U i b))
      = 2 * sumTo u (fun i => S i a * J i * (S i b * U i b))
        + 2 * (u : Int) * sumTo u (fun i => S i a * J i * S i b) := by
  rw [sumTo_two u _ (fun i => S i a * J i * (S i b * U i b)) (fun i => S i a * J i * S i b) 2 (2 * (u : Int))]
  intro i hi
  simp only [dS_tl hi hb, dS_tr hi, dS_bl hb, dS_br, dU_tl hi hb, dU_bl hb, dJ_top hi, dJ_bot]
  grind

/-- The doubled block is again a block that can be stacked. -/
theorem StackBlock.double (h : StackBlock u S U J) :
    StackBlock (u + u) (dS u S J) (dU u U) (dJ u) where
  sgn := by
    intro i hi j hj
    by_cases hiu : i < u <;> by_cases hju : j < u
    · rw [dS_tl hiu hju]; exact h.sgn i hiu j hju
    · obtain ⟨j', rfl⟩ : ∃ j', j = u + j' := ⟨j - u, by omega⟩
      rw [dS_tr hiu]
      rcases h.jsg i hiu with hJ | hJ <;> rcases h.sgn i hiu j' (by omega) with hS | hS <;> simp [hJ, hS]
    · obtain ⟨i', rfl⟩ : ∃ i', i = u + i' := ⟨i - u, by omega⟩
      rw [dS_bl hju]; exact h.sgn i' (by omega) j hju
    · obtain ⟨i', rfl⟩ : ∃ i', i = u + i' := ⟨i - u, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = u + j' := ⟨j - u, by omega⟩
      rw [dS_br]
      rcases h.jsg i' (by omega) with hJ | hJ <;> rcases h.sgn i' (by omega) j' (by omega) with hS | hS <;>
        simp [hJ, hS]
  jsg := by
    intro i _
    unfold dJ
    split <;> simp
  lat := by
    intro j hj
    rw [map_range_two, odd_two]
    by_cases hju : j < u
    · have e1 : (List.range u).map (fun i => dU u U i j) = (List.range u).map (fun i : Nat => U i j) :=
        List.map_congr_left (fun i hi => dU_tl (List.mem_range.mp hi) hju)
      have e2 : (List.range u).map (fun i => dU u U (u + i) j)
          = ((List.range u).map (fun i : Nat => U i j)).map (fun x => x + 2 * (u : Int)) := by
        rw [List.map_map]
        exact List.map_congr_left (fun i _ => dU_bl hju)
      rw [e1, e2]
      exact (h.lat j hju).append ((h.lat j hju).map _)
    · obtain ⟨j', rfl⟩ : ∃ j', j = u + j' := ⟨j - u, by omega⟩
      have hj' : j' < u := by omega
      have e1 : (List.range u).map (fun i => dU u U i (u + j'))
          = ((List.range u).map (fun i : Nat => U i j')).map (fun x => x + 2 * (u : Int)) := by
        rw [List.map_map]
        exact List.map_congr_left (fun i hi => dU_tr (List.mem_range.mp hi))
      have e2 : (List.range u).map (fun i => dU u U (u + i) (u + j')) = (List.range u).map (fun i : Nat => U i j') :=
        List.map_congr_left (fun i _ => dU_br)
      rw [e1, e2]
      exact List.perm_append_comm.trans ((h.lat j' hj').append ((h.lat j' hj').map _))
  orth := by
    intro n a b ha hb hab
    by_cases hau : a < u <;> by_cases hbu : b < u
    · rw [sumTo_two u _ (fun i => (S i a * (U i a + n)) * (S i b * (U i b + n)))
        (fun i => (S i a * (U i a + (n + 2 * (u : Int)))) * (S i b * (U i b + (n + 2 * (u : Int))))) 1 1]
      · rw [h.orth n a b hau hbu hab, h.orth _ a b hau hbu hab]; simp
      · intro i hi
        simp only [dS_tl hi hau, dS_tl hi hbu, dS_bl hau, dS_bl hbu, dU_tl hi hau, dU_tl hi hbu,
          dU_bl hau, dU_bl hbu]
        grind
    · obtain ⟨b', rfl⟩ : ∃ b', b = u + b' := ⟨b - u, by omega⟩
      exact double_orth_LR h n hau (by omega)
    · obtain ⟨a', rfl⟩ : ∃ a', a = u + a' := ⟨a - u, by omega⟩
      rw [sumTo_congr (fun i _ => Int.mul_comm _ _)]
      exact double_orth_LR h n hbu (by omega)
    · obtain ⟨a', rfl⟩ : ∃ a', a = u + a' := ⟨a - u, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = u + b' := ⟨b - u, by omega⟩
      have ha' : a' < u := by omega
      have hb' : b' < u := by omega
      have hab' : a' ≠ b' := by omega
      rw [sumTo_two u _ (fun i => (S i a' * (U i a' + (n + 2 * (u : Int)))) * (S i b' * (U i b' + (n + 2 * (u : Int)))))
        (fun i => (S i a' * (U i a' + n)) * (S i b' * (U i b' + n))) 1 1]
      · rw [h.orth n a' b' ha' hb' hab', h.orth _ a' b' ha' hb' hab']; simp
      · intro i hi
        simp only [dS_tr hi, dS_br, dU_tr hi, dU_br]
        rcases h.jsg i hi with hJ | hJ <;> rw [hJ] <;> grind
  symm := by
    intro a b ha hb
    by_cases hau : a < u <;> by_cases hbu : b < u
    · rw [double_M_LL a b hau hbu, double_M_LL b a hbu hau]
      congr 1
      exact sumTo_congr (fun i _ => Int.mul_comm _ _)
    · obtain ⟨b', rfl⟩ : ∃ b', b = u + b' := ⟨b - u, by omega⟩
      have hb' : b' < u := by omega
      rw [double_M_LR a b' hau, double_M_RL b' a hau, h.symm a b' hau hb']
      congr 2
      exact sumTo_congr (fun i _ => by grind)
    · obtain ⟨a', rfl⟩ : ∃ a', a = u + a' := ⟨a - u, by omega⟩
      have ha' : a' < u := by omega
      rw [double_M_RL a' b hbu, double_M_LR b a' hbu, h.symm a' b ha' hbu]
      congr 2
      exact sumTo_congr (fun i _ => by grind)
    · obtain ⟨a', rfl⟩ : ∃ a', a = u + a' := ⟨a - u, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = u + b' := ⟨b - u, by omega⟩
      rw [double_M_RR h a' b', double_M_RR h b' a']
      congr 1
      exact sumTo_congr (fun i _ => Int.mul_comm _ _)

end double

/-! ## The block of order 2 -/

def S1 (i j : Nat) : Int := if i = 1 ∧ j = 1 then -1 else 1
def U1 (i j : Nat) : Int := if i = j then 1 else 3
def J1 (i : Nat) : Int := if i = 0 then -1 else 1

theorem base_block : StackBlock 2 S1 U1 J1 where
  sgn := by intro i _ j _; unfold S1; split <;> simp
  jsg := by intro i _; unfold J1; split <;> simp
  lat := by
    intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide
  orth := by
    intro n j₁ j₂ h1 h2 hne
    have : (j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 1 ∧ j₂ = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sumTo, S1, U1] <;> grind
  symm := by
    intro j₁ j₂ h1 h2
    have e1 : j₁ = 0 ∨ j₁ = 1 := by omega
    have e2 : j₂ = 0 ∨ j₂ = 1 := by omega
    rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> simp [sumTo, S1, U1, J1]

theorem exists_stackBlock : ∀ c : Nat, ∃ (S U : Nat → Nat → Int) (J : Nat → Int), StackBlock (2 ^ (c + 1)) S U J
  | 0 => ⟨S1, U1, J1, base_block⟩
  | c + 1 => by
      obtain ⟨S, U, J, h⟩ := exists_stackBlock c
      have e : 2 ^ (c + 1 + 1) = 2 ^ (c + 1) + 2 ^ (c + 1) := by rw [Nat.pow_succ]; omega
      rw [e]
      exact ⟨_, _, _, h.double⟩

/-! ## Stacking -/

/-- With both signs present, the signs of the entries do not matter. -/
theorem perm_pm (s a : Nat → Int) : ∀ l : List Nat, (∀ i, i ∈ l → s i = 1 ∨ s i = -1) →
    (l.map (fun i => s i * a i) ++ l.map (fun i => -(s i * a i))).Perm (l.map a ++ l.map (fun i => -a i))
  | [], _ => by simp
  | x :: xs, h => by
      have ih := perm_pm s a xs (fun i hi => h i (by simp [hi]))
      simp only [List.map_cons, List.cons_append]
      rcases h x (by simp) with hs | hs
      · simp only [hs, Int.one_mul]
        exact (List.perm_middle.trans ((ih.cons _).trans List.perm_middle.symm)).cons _
      · simp only [hs, Int.neg_mul, Int.one_mul, Int.neg_neg]
        exact (List.perm_middle.cons _).trans
          ((List.Perm.swap _ _ _).trans (((ih.cons _).trans List.perm_middle.symm).cons _))

/-- The levels for `n + 2u` runs are those for `n` runs and `±(n+1), ±(n+3), …, ±(n+2u-1)`. -/
theorem levels_stack (n u : Nat) :
    (levels n ++ (List.range u).map (fun i : Nat => (2 * (i : Int) + 1) + (n : Int))
        ++ (List.range u).map (fun i : Nat => -((2 * (i : Int) + 1) + (n : Int)))).Perm
      (levels (n + 2 * u)) := by
  have hsplit : levels (n + 2 * u)
      = (List.range u).map (fun t : Nat => 2 * (t : Int) - (((n : Int) + 2 * (u : Int)) - 1))
        ++ (levels n ++ (List.range u).map (fun i : Nat => (2 * (i : Int) + 1) + (n : Int))) := by
    have e : n + 2 * u = u + (n + u) := by omega
    have r : List.range (u + (n + u))
        = List.range u ++ ((List.range n).map (fun x => u + x) ++ (List.range u).map (fun x => u + (n + x))) := by
      rw [List.range_add, List.range_add, List.map_append, List.map_map]
      rfl
    unfold levels
    rw [e, r, List.map_append, List.map_append, List.map_map, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro t _
      push_cast
      omega
    · congr 1
      · apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply]
        push_cast
        omega
      · apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply]
        push_cast
        omega
  have hneg : ((List.range u).map (fun i : Nat => -((2 * (i : Int) + 1) + (n : Int)))).Perm
      ((List.range u).map (fun t : Nat => 2 * (t : Int) - (((n : Int) + 2 * (u : Int)) - 1))) := by
    have h := (rev_perm u).map (fun i : Nat => -((2 * (i : Int) + 1) + (n : Int)))
    rw [List.map_map] at h
    have e : (List.range u).map ((fun i : Nat => -((2 * (i : Int) + 1) + (n : Int))) ∘ (fun l => u - 1 - l))
        = (List.range u).map (fun t : Nat => 2 * (t : Int) - (((n : Int) + 2 * (u : Int)) - 1)) := by
      apply List.map_congr_left
      intro t ht
      have := List.mem_range.mp ht
      simp only [Function.comp_apply]
      omega
    rw [e] at h
    exact h.symm
  rw [hsplit]
  exact List.perm_append_comm.trans (hneg.append_right _)

/-- Stacking a design, a block and the negative of the block. -/
theorem stack_block {u n k : Nat} {S U : Nat → Nat → Int} {J : Nat → Int} (hB : StackBlock u S U J)
    (hk : k ≤ u) {D : List (List Int)} (hD : IsOLH n k D) :
    IsOLH (n + 2 * u) k
      (D ++ mkRows u k (fun i j => S i j * (U i j + (n : Int)))
         ++ mkRows u k (fun i j => -(S i j * (U i j + (n : Int))))) := by
  obtain ⟨hlen, hrows, hperm, horth⟩ := hD
  have hcol : ∀ j, j < k →
      col (D ++ mkRows u k (fun i j => S i j * (U i j + (n : Int)))
           ++ mkRows u k (fun i j => -(S i j * (U i j + (n : Int))))) j
        = col D j ++ (List.range u).map (fun i => S i j * (U i j + (n : Int)))
            ++ (List.range u).map (fun i => -(S i j * (U i j + (n : Int)))) := by
    intro j hj
    have e : ∀ X Y Z : List (List Int), col (X ++ Y ++ Z) j = col X j ++ col Y j ++ col Z j := by
      intro X Y Z; simp [col]
    rw [e, col_mkRows _ _ _ _ hj, col_mkRows _ _ _ _ hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mkRows, hlen]; omega
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact hrows r hr
    · simp only [mkRows, List.mem_map] at hr
      obtain ⟨_, _, rfl⟩ := hr
      simp
    · simp only [mkRows, List.mem_map] at hr
      obtain ⟨_, _, rfl⟩ := hr
      simp
  · intro j hj
    have hju : j < u := by omega
    rw [hcol j hj, List.append_assoc]
    have hpm := perm_pm (fun i => S i j) (fun i => U i j + (n : Int)) (List.range u)
      (fun i hi => hB.sgn i (List.mem_range.mp hi) j hju)
    have hA := (hB.lat j hju).map (fun x => x + (n : Int))
    have hN := (hB.lat j hju).map (fun x => -(x + (n : Int)))
    rw [List.map_map, List.map_map] at hA hN
    have h1 := (hperm j hj).append (hpm.trans (hA.append hN))
    have h2 := levels_stack n u
    rw [List.append_assoc] at h2
    exact h1.trans h2
  · intro j₁ hj₁ j₂ hj₂ hne
    rw [hcol j₁ hj₁, hcol j₂ hj₂]
    rw [dot_append_eq _ _ _ _ (by simp [col]), dot_append_eq _ _ _ _ (by simp [col]),
      horth j₁ hj₁ j₂ hj₂ hne, dot_map_range, dot_map_range]
    rw [sumTo_congr (g := fun i => (S i j₁ * (U i j₁ + (n : Int))) * (S i j₂ * (U i j₂ + (n : Int))))
      (fun i _ => Int.neg_mul_neg _ _)]
    rw [hB.orth (n : Int) j₁ j₂ (by omega) (by omega) hne]
    simp

/-- **Proposition 1 for every c.** -/
theorem stack_pow (c n k : Nat) (hc : 1 ≤ c) (hk : k ≤ 2 ^ c) (h : ∃ D : List (List Int), IsOLH n k D) :
    ∃ D : List (List Int), IsOLH (n + 2 ^ (c + 1)) k D := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨D, hD⟩ := h
  obtain ⟨S, U, J, hB⟩ := exists_stackBlock c
  have e : 2 ^ (c + 1 + 1) = 2 * 2 ^ (c + 1) := by rw [Nat.pow_succ]; omega
  rw [e]
  exact ⟨_, stack_block hB hk hD⟩

/-- Proposition 1, applied `t` times. -/
theorem stack_pow_iter (c n k : Nat) (hc : 1 ≤ c) (hk : k ≤ 2 ^ c) (h : ∃ D : List (List Int), IsOLH n k D) :
    ∀ t : Nat, ∃ D : List (List Int), IsOLH (n + 2 ^ (c + 1) * t) k D
  | 0 => by simpa using h
  | t + 1 => by
      have ih := stack_pow_iter c n k hc hk h t
      have e : n + 2 ^ (c + 1) * (t + 1) = (n + 2 ^ (c + 1) * t) + 2 ^ (c + 1) := by
        rw [Nat.mul_succ]; omega
      rw [e]
      exact stack_pow c _ k hc hk ih

#print axioms stack_pow

end OLH
