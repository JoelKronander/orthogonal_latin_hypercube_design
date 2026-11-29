import RuleMain
/-!
# Field data from a shift register

Vectors are coefficient lists (constant term first) of polynomials of degree `< d` over `F_2`.
For `f = [f_0, ..., f_(d-1)]`, `stepF f` is multiplication by `t` modulo
`t^d + f_(d-1) t^(d-1) + ... + f_0`, and `adjF f` is its transpose.

* `adj_stepF`: `<stepF f y, ξ> = <y, adjF f ξ>`.
* `stepF_vxor`: `stepF f` is additive.  `inj_stepF`, `inj_adjF`: both are injective if `f_0 = 1`.
* `toNat`, `stepN`, `orbitN`: the register on states encoded as natural numbers, and one pass
  along the orbit of `1` that checks that it returns to `1` after exactly the given number of
  steps and not before (`orbit_of_orbitN` transfers this to bit vectors).
* `regData`: the field data `PrimData k` from a register whose orbit has length `2^d - 1`.

Core Lean 4 only.
-/
namespace OLH

/-- The last entry of a bit vector (`false` for the empty vector). -/
def lastBit : List Bool → Bool
  | [] => false
  | [a] => a
  | _ :: b :: l => lastBit (b :: l)

/-- Multiplication by `t` modulo `t^d + f`. -/
def stepF (f y : List Bool) : List Bool :=
  if lastBit y then vxor (false :: y.dropLast) f else false :: y.dropLast

/-- The transpose of `stepF f`. -/
def adjF (f ξ : List Bool) : List Bool := ξ.tail ++ [bdot f ξ]

/-- `stepF f` applied `n` times. -/
def iterF (f : List Bool) : Nat → List Bool → List Bool
  | 0, y => y
  | n + 1, y => iterF f n (stepF f y)

theorem vxor_nil_left (b : List Bool) : vxor [] b = [] := by cases b <;> rfl
theorem vxor_nil_right (a : List Bool) : vxor a [] = [] := by cases a <;> rfl

theorem length_vxor : ∀ (a b : List Bool), a.length = b.length → (vxor a b).length = a.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by simp [vxor, length_vxor a b (by simpa using h)]

theorem length_unitv : ∀ (d j : Nat), (unitv d j).length = d
  | 0, _ => rfl
  | d + 1, 0 => by simp [unitv]
  | d + 1, j + 1 => by simp [unitv, length_unitv d j]

theorem len_stepF (f y : List Bool) (hy : y.length = f.length) (hpos : f ≠ []) :
    (stepF f y).length = f.length := by
  have h0 : 0 < f.length := List.length_pos_iff.mpr hpos
  have hl : (false :: y.dropLast).length = f.length := by
    simp [List.length_dropLast]; omega
  unfold stepF
  split
  · rw [length_vxor _ _ hl, hl]
  · exact hl

theorem iterF_succ (f : List Bool) : ∀ (n : Nat) (y : List Bool),
    iterF f (n + 1) y = stepF f (iterF f n y)
  | 0, y => rfl
  | n + 1, y => by
      show iterF f (n + 1) (stepF f y) = stepF f (iterF f n (stepF f y))
      exact iterF_succ f n (stepF f y)

theorem iterF_add (f : List Bool) : ∀ (a b : Nat) (y : List Bool),
    iterF f (a + b) y = iterF f b (iterF f a y)
  | 0, b, y => by simp [iterF]
  | a + 1, b, y => by
      have e : a + 1 + b = (a + b) + 1 := by omega
      rw [e]
      show iterF f (a + b) (stepF f y) = iterF f b (iterF f a (stepF f y))
      exact iterF_add f a b (stepF f y)

theorem len_iterF (f : List Bool) (hpos : f ≠ []) : ∀ (n : Nat) (y : List Bool),
    y.length = f.length → (iterF f n y).length = f.length
  | 0, _, h => h
  | n + 1, y, h => len_iterF f hpos n (stepF f y) (len_stepF f y h hpos)

/-! ## The transpose -/

theorem bdot_snoc : ∀ (y r : List Bool) (c : Bool), y.length = r.length + 1 →
    bdot y (r ++ [c]) = xor (bdot y r) (lastBit y && c)
  | [], r, c, h => by simp at h
  | [b], [], c, _ => by simp [bdot, lastBit]
  | [b], _ :: _, c, h => by simp at h
  | b :: b' :: y, [], c, h => by simp at h
  | b :: b' :: y, s :: r, c, h => by
      have ih := bdot_snoc (b' :: y) r c (by simpa using h)
      rw [List.cons_append]
      simp only [bdot, lastBit]
      rw [ih]
      generalize (b && s) = u
      generalize bdot (b' :: y) r = w
      generalize (lastBit (b' :: y) && c) = z
      cases u <;> cases w <;> cases z <;> rfl

theorem bdot_dropLast : ∀ (y r : List Bool), r.length < y.length → bdot y.dropLast r = bdot y r
  | [], r, h => by simp at h
  | [b], [], _ => by simp [bdot_nil_right]
  | [b], _ :: _, h => by simp at h
  | b :: b' :: y, [], _ => by simp [bdot_nil_right]
  | b :: b' :: y, s :: r, h => by
      simp only [List.dropLast_cons₂, bdot]
      rw [bdot_dropLast (b' :: y) r (by simp at h ⊢; omega)]

/-- `adjF f` is the transpose of `stepF f`. -/
theorem adj_stepF (f y ξ : List Bool) (hf : f.length = ξ.length) (hy : y.length = ξ.length)
    (hpos : ξ ≠ []) : bdot (stepF f y) ξ = bdot y (adjF f ξ) := by
  cases ξ with
  | nil => exact absurd rfl hpos
  | cons a r =>
    have hr : y.length = r.length + 1 := by simpa using hy
    have hfr : f.length = r.length + 1 := by simpa using hf
    unfold adjF stepF
    rw [List.tail_cons, bdot_snoc y r _ hr]
    have hB : bdot (false :: y.dropLast) (a :: r) = bdot y r := by
      simp only [bdot, Bool.false_and, Bool.false_xor]
      exact bdot_dropLast y r (by omega)
    cases hl : lastBit y
    · simp [hB]
    · have hlen : (false :: y.dropLast).length = f.length := by
        simp [List.length_dropLast]; omega
      simp only [if_true, Bool.true_and]
      rw [bdot_vxor _ _ _ hlen, hB]

theorem len_adjF (f ξ : List Bool) (hpos : ξ ≠ []) : (adjF f ξ).length = ξ.length := by
  cases ξ with
  | nil => exact absurd rfl hpos
  | cons a r => simp [adjF]

theorem inj_adjF (f' ξ ξ' : List Bool) (hl : ξ.length = ξ'.length) (hne : ξ ≠ [])
    (h : adjF (true :: f') ξ = adjF (true :: f') ξ') : ξ = ξ' := by
  cases ξ with
  | nil => exact absurd rfl hne
  | cons a r =>
    cases ξ' with
    | nil => simp at hl
    | cons a' r' =>
      unfold adjF at h
      simp only [List.tail_cons] at h
      obtain ⟨hr, hc⟩ := List.append_inj h (by simpa using hl)
      subst hr
      simp only [List.cons.injEq, and_true, bdot, Bool.true_and] at hc
      rw [bool_cancel' a a' _ hc]

/-! ## Additivity and injectivity of the step -/

theorem lastBit_vxor : ∀ (a b : List Bool), a.length = b.length →
    lastBit (vxor a b) = xor (lastBit a) (lastBit b)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [x], [y], _ => rfl
  | [x], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [y], h => by simp at h
  | x :: x' :: a, y :: y' :: b, h => by
      have ih := lastBit_vxor (x' :: a) (y' :: b) (by simpa using h)
      simp only [vxor, lastBit] at ih ⊢
      exact ih

theorem dropLast_vxor : ∀ (a b : List Bool), a.length = b.length →
    (vxor a b).dropLast = vxor a.dropLast b.dropLast
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [x], [y], _ => rfl
  | [x], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [y], h => by simp at h
  | x :: x' :: a, y :: y' :: b, h => by
      have ih := dropLast_vxor (x' :: a) (y' :: b) (by simpa using h)
      simp only [vxor, List.dropLast_cons₂] at ih ⊢
      rw [ih]

theorem vxor_right_comm : ∀ (a b f : List Bool), vxor (vxor a b) f = vxor (vxor a f) b
  | [], b, f => by rw [vxor_nil_left, vxor_nil_left, vxor_nil_left]
  | x :: a, [], f => by rw [vxor_nil_right, vxor_nil_left, vxor_nil_right]
  | x :: a, y :: b, [] => by rw [vxor_nil_right, vxor_nil_right, vxor_nil_left]
  | x :: a, y :: b, z :: f => by
      simp only [vxor]
      rw [vxor_right_comm a b f]
      cases x <;> cases y <;> cases z <;> rfl

theorem vxor_assoc : ∀ (a b f : List Bool), vxor (vxor a b) f = vxor a (vxor b f)
  | [], b, f => by rw [vxor_nil_left, vxor_nil_left, vxor_nil_left]
  | x :: a, [], f => by rw [vxor_nil_right, vxor_nil_left, vxor_nil_right]
  | x :: a, y :: b, [] => by rw [vxor_nil_right, vxor_nil_right, vxor_nil_right]
  | x :: a, y :: b, z :: f => by
      simp only [vxor]
      rw [vxor_assoc a b f]
      cases x <;> cases y <;> cases z <;> rfl

theorem vxor_cancel_mid : ∀ (a b f : List Bool), a.length = f.length → b.length = f.length →
    vxor (vxor a f) (vxor b f) = vxor a b
  | [], b, f, _, _ => by rw [vxor_nil_left, vxor_nil_left, vxor_nil_left]
  | x :: a, [], f, h1, h2 => by simp at h1 h2; omega
  | x :: a, y :: b, [], h1, _ => by simp at h1
  | x :: a, y :: b, z :: f, h1, h2 => by
      simp only [vxor]
      rw [vxor_cancel_mid a b f (by simpa using h1) (by simpa using h2)]
      cases x <;> cases y <;> cases z <;> rfl

theorem vxor_cancel : ∀ (a b f : List Bool), a.length = f.length → b.length = f.length →
    vxor a f = vxor b f → a = b
  | [], [], f, _, _, _ => rfl
  | [], y :: b, f, h1, h2, _ => by simp at h1 h2; omega
  | x :: a, [], f, h1, h2, _ => by simp at h1 h2; omega
  | x :: a, y :: b, [], h1, _, _ => by simp at h1
  | x :: a, y :: b, z :: f, h1, h2, h => by
      simp only [vxor, List.cons.injEq] at h
      have e := vxor_cancel a b f (by simpa using h1) (by simpa using h2) h.2
      rw [e, bool_cancel' x y z h.1]

/-- `stepF f` is additive. -/
theorem stepF_vxor (f a b : List Bool) (hfa : a.length = f.length) (hfb : b.length = f.length)
    (hpos : f ≠ []) : stepF f (vxor a b) = vxor (stepF f a) (stepF f b) := by
  have h0 : 0 < f.length := List.length_pos_iff.mpr hpos
  have hab : a.length = b.length := by omega
  have hD : false :: (vxor a b).dropLast = vxor (false :: a.dropLast) (false :: b.dropLast) := by
    rw [dropLast_vxor a b hab]; rfl
  have hlA : (false :: a.dropLast).length = f.length := by simp [List.length_dropLast]; omega
  have hlB : (false :: b.dropLast).length = f.length := by simp [List.length_dropLast]; omega
  unfold stepF
  rw [lastBit_vxor a b hab, hD]
  cases ha : lastBit a <;> cases hb : lastBit b
  · simp
  · simp; exact vxor_assoc _ _ _
  · simp; exact vxor_right_comm _ _ _
  · simp; exact (vxor_cancel_mid _ _ _ hlA hlB).symm

theorem append_lastBit : ∀ y : List Bool, y ≠ [] → y.dropLast ++ [lastBit y] = y
  | [], h => absurd rfl h
  | [a], _ => rfl
  | a :: b :: l, _ => by
      simp only [List.dropLast_cons₂, lastBit, List.cons_append]
      rw [append_lastBit (b :: l) (by simp)]

/-- `stepF f` is injective when the constant coefficient of `f` is `1`. -/
theorem inj_stepF (f' y y' : List Bool) (hy : y.length = f'.length + 1)
    (hy' : y'.length = f'.length + 1) (h : stepF (true :: f') y = stepF (true :: f') y') :
    y = y' := by
  have e := append_lastBit y (by intro h0; simp [h0] at hy)
  have e' := append_lastBit y' (by intro h0; simp [h0] at hy')
  have hl : y.dropLast.length = f'.length := by simp [List.length_dropLast, hy]
  have hl' : y'.dropLast.length = f'.length := by simp [List.length_dropLast, hy']
  unfold stepF at h
  cases hb : lastBit y <;> cases hb' : lastBit y' <;> simp [hb, hb', vxor] at h
  · rw [← e, ← e', hb, hb', h]
  · rw [← e, ← e', hb, hb', vxor_cancel _ _ _ hl hl' h]

theorem inj_iterF (f' : List Bool) : ∀ (n : Nat) (y y' : List Bool),
    y.length = f'.length + 1 → y'.length = f'.length + 1 →
    iterF (true :: f') n y = iterF (true :: f') n y' → y = y'
  | 0, _, _, _, _, h => h
  | n + 1, y, y', h1, h2, h =>
      inj_stepF f' y y' h1 h2
        (inj_iterF f' n _ _ (len_stepF (true :: f') y (by simpa using h1) (by simp))
          (len_stepF (true :: f') y' (by simpa using h2) (by simp)) h)

/-! ## The register on natural numbers (for fast kernel computation)

A bit vector `[b_0, b_1, ...]` is encoded as the number `Σ b_i 2^i`.  The kernel computes with
natural numbers quickly, so the long orbit check is done on the encoded states. -/

/-- The number with binary digits `l` (lowest first). -/
def toNat : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * toNat l

theorem toNat_lt : ∀ l : List Bool, toNat l < 2 ^ l.length
  | [] => by simp [toNat]
  | b :: l => by
      have := toNat_lt l
      simp only [toNat, List.length_cons, Nat.pow_succ]
      split <;> omega

theorem toNat_inj : ∀ (a b : List Bool), a.length = b.length → toNat a = toNat b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, e => by
      simp only [toNat] at e
      have e1 : toNat a = toNat b := by
        revert e; cases x <;> cases y <;> simp <;> omega
      have e2 : x = y := by
        revert e; cases x <;> cases y <;> simp <;> omega
      rw [toNat_inj a b (by simpa using h) e1, e2]

theorem toNat_snoc : ∀ (l : List Bool) (b : Bool),
    toNat (l ++ [b]) = toNat l + 2 ^ l.length * (if b then 1 else 0)
  | [], b => by simp [toNat]
  | x :: l, b => by
      simp only [List.cons_append, toNat, toNat_snoc l b, List.length_cons, Nat.pow_succ]
      split <;> split <;> omega

theorem toNat_zeros : ∀ n : Nat, toNat (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, toNat, toNat_zeros n]

theorem toNat_unitv (d : Nat) (hd : 0 < d) : toNat (unitv d 0) = 1 := by
  cases d with
  | zero => omega
  | succ d => simp [unitv, toNat, toNat_zeros]

theorem xor_bit (x y : Bool) (A B : Nat) :
    ((if x then 1 else 0) + 2 * A) ^^^ ((if y then 1 else 0) + 2 * B)
      = (if xor x y then 1 else 0) + 2 * (A ^^^ B) := by
  generalize hL : ((if x then 1 else 0) + 2 * A) = a
  generalize hR : ((if y then 1 else 0) + 2 * B) = b
  have ha2 : a / 2 = A := by subst hL; split <;> omega
  have hb2 : b / 2 = B := by subst hR; split <;> omega
  have ham : a % 2 = if x then 1 else 0 := by subst hL; split <;> omega
  have hbm : b % 2 = if y then 1 else 0 := by subst hR; split <;> omega
  have hd : (a ^^^ b) / 2 = A ^^^ B := by rw [Nat.xor_div_two, ha2, hb2]
  have hm := @Nat.xor_mod_two_eq_one a b
  have hmod : (a ^^^ b) % 2 = if xor x y then 1 else 0 := by
    cases x <;> cases y <;> simp at ham hbm ⊢ <;> omega
  omega

theorem toNat_vxor : ∀ (a b : List Bool), a.length = b.length →
    toNat (vxor a b) = toNat a ^^^ toNat b
  | [], [], _ => by simp [vxor, toNat]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
      simp only [vxor, toNat]
      rw [xor_bit, toNat_vxor a b (by simpa using h)]

/-- The step of the register on encoded states. -/
def stepN (d fN y : Nat) : Nat :=
  if y < 2 ^ (d - 1) then 2 * y else (2 * (y - 2 ^ (d - 1))) ^^^ fN

theorem toNat_stepF (f y : List Bool) (hy : y.length = f.length) (hpos : f ≠ []) :
    toNat (stepF f y) = stepN f.length (toNat f) (toNat y) := by
  have h0 : 0 < f.length := List.length_pos_iff.mpr hpos
  have hne : y ≠ [] := by intro h; rw [h] at hy; simp at hy; omega
  have hD : y.dropLast.length = f.length - 1 := by simp [List.length_dropLast, hy]
  have hlt := toNat_lt y.dropLast
  rw [hD] at hlt
  have hy' := toNat_snoc y.dropLast (lastBit y)
  rw [append_lastBit y hne, hD] at hy'
  have hlen : (false :: y.dropLast).length = f.length := by simp [hD]; omega
  have hF : toNat (false :: y.dropLast) = 2 * toNat y.dropLast := by simp [toNat]
  unfold stepF stepN
  cases hl : lastBit y
  · rw [hl] at hy'
    have hy'' : toNat y = toNat y.dropLast := by simpa using hy'
    rw [if_neg (by simp), if_pos (by omega), hF, hy'']
  · rw [hl] at hy'
    have hy'' : toNat y = toNat y.dropLast + 2 ^ (f.length - 1) := by simpa using hy'
    rw [if_pos rfl, if_neg (by omega), toNat_vxor _ _ hlen, hF]
    have e : toNat y - 2 ^ (f.length - 1) = toNat y.dropLast := by omega
    rw [e]

/-- `stepN` applied `n` times. -/
def iterN (d fN : Nat) : Nat → Nat → Nat
  | 0, y => y
  | n + 1, y => iterN d fN n (stepN d fN y)

theorem toNat_iterF (f : List Bool) (hpos : f ≠ []) : ∀ (n : Nat) (y : List Bool),
    y.length = f.length → toNat (iterF f n y) = iterN f.length (toNat f) n (toNat y)
  | 0, _, _ => rfl
  | n + 1, y, h => by
      show toNat (iterF f n (stepF f y))
        = iterN f.length (toNat f) n (stepN f.length (toNat f) (toNat y))
      rw [toNat_iterF f hpos n (stepF f y) (len_stepF f y h hpos), toNat_stepF f y h hpos]

/-- One pass along an orbit: `y, step y, ..., step^(n-1) y` are different from `1`, and
`step^n y = 1`. -/
def orbitN (d fN : Nat) : Nat → Nat → Bool
  | 0, y => decide (y = 1)
  | n + 1, y => !(decide (y = 1)) && orbitN d fN n (stepN d fN y)

theorem orbitN_spec (d fN : Nat) : ∀ (n y : Nat), orbitN d fN n y = true →
    (∀ t : Nat, t < n → iterN d fN t y ≠ 1) ∧ iterN d fN n y = 1
  | 0, y, h => by
      simp only [orbitN, decide_eq_true_eq] at h
      exact ⟨fun t ht => by omega, h⟩
  | n + 1, y, h => by
      simp only [orbitN, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨ih1, ih2⟩ := orbitN_spec d fN n (stepN d fN y) h.2
      refine ⟨fun t ht => ?_, ih2⟩
      cases t with
      | zero => exact h.1
      | succ t => exact ih1 t (by omega)

/-- The orbit of `1` under `stepF f` returns to `1` after exactly `n + 1` steps. -/
theorem orbit_of_orbitN (f : List Bool) (hpos : f ≠ []) (n : Nat)
    (h : orbitN f.length (toNat f) n (stepN f.length (toNat f) 1) = true) :
    iterF f (n + 1) (unitv f.length 0) = unitv f.length 0
      ∧ ∀ t : Nat, 0 < t → t < n + 1 → iterF f t (unitv f.length 0) ≠ unitv f.length 0 := by
  have h0 : 0 < f.length := List.length_pos_iff.mpr hpos
  have hu := toNat_unitv f.length h0
  have hlu := length_unitv f.length 0
  obtain ⟨o1, o2⟩ := orbitN_spec _ _ _ _ h
  have key : ∀ t : Nat, toNat (iterF f (t + 1) (unitv f.length 0))
      = iterN f.length (toNat f) t (stepN f.length (toNat f) 1) := by
    intro t
    rw [toNat_iterF f hpos (t + 1) _ hlu, hu]
    rfl
  constructor
  · apply toNat_inj _ _ (by rw [len_iterF f hpos _ _ hlu, hlu])
    rw [key n, o2, hu]
  · intro t ht1 ht2 heq
    have e : t = (t - 1) + 1 := by omega
    rw [e] at heq
    have := key (t - 1)
    rw [heq, hu] at this
    exact o1 (t - 1) (by omega) this.symm

/-- (R3) from: the step is injective, the orbit of `e` returns to `e` after `Q` steps and not
before. -/
theorem iterF_eq_iff (f' e : List Bool) (Q : Nat) (hQ : 0 < Q) (he : e.length = f'.length + 1)
    (hper : iterF (true :: f') Q e = e)
    (hno : ∀ t : Nat, 0 < t → t < Q → iterF (true :: f') t e ≠ e) (a b : Nat) :
    iterF (true :: f') a e = iterF (true :: f') b e ↔ a % Q = b % Q := by
  have hadd : ∀ r x : Nat, iterF (true :: f') (r + Q * x) e = iterF (true :: f') r e := by
    intro r x
    induction x with
    | zero => simp
    | succ x ih =>
      have e1 : r + Q * (x + 1) = Q + (r + Q * x) := by rw [Nat.mul_succ]; omega
      rw [e1, iterF_add, hper, ih]
  have hmod : ∀ a : Nat, iterF (true :: f') a e = iterF (true :: f') (a % Q) e := by
    intro a
    have := hadd (a % Q) (a / Q)
    rw [Nat.mod_add_div] at this
    exact this
  have hsmall : ∀ r r' : Nat, r ≤ r' → r' < Q →
      iterF (true :: f') r e = iterF (true :: f') r' e → r = r' := by
    intro r r' hle hlt heq
    have e1 : r' = (r' - r) + r := by omega
    rw [e1, iterF_add] at heq
    have h1 := inj_iterF f' r e (iterF (true :: f') (r' - r) e) he
      (len_iterF (true :: f') (by simp) _ e (by simpa using he)) heq
    by_cases h0 : r' - r = 0
    · omega
    · exact absurd h1.symm (hno (r' - r) (by omega) (by omega))
  constructor
  · intro h
    rw [hmod a, hmod b] at h
    have ha := Nat.mod_lt a hQ
    have hb := Nat.mod_lt b hQ
    by_cases hle : a % Q ≤ b % Q
    · exact hsmall _ _ hle hb h
    · exact (hsmall _ _ (by omega) ha h.symm).symm
  · intro h
    rw [hmod a, hmod b, h]

/-- (R4) for all `j` from `j = 0`, by additivity of the step. -/
theorem rec_of_base (f e : List Bool) (κ h : Nat) (hpos : f ≠ []) (he : e.length = f.length)
    (hbase : vxor (iterF f (κ + 1) e) (iterF f κ e) = iterF f h e) :
    ∀ j : Nat, vxor (iterF f (κ + 1 + j) e) (iterF f (κ + j) e) = iterF f (h + j) e
  | 0 => hbase
  | j + 1 => by
      have ih := rec_of_base f e κ h hpos he hbase j
      have e1 : κ + 1 + (j + 1) = (κ + 1 + j) + 1 := by omega
      have e2 : κ + (j + 1) = (κ + j) + 1 := by omega
      have e3 : h + (j + 1) = (h + j) + 1 := by omega
      rw [e1, e2, e3, iterF_succ, iterF_succ, iterF_succ,
        ← stepF_vxor f _ _ (len_iterF f hpos _ e he) (len_iterF f hpos _ e he) hpos, ih]

/-! ## The field data of a register -/

/-- All the hypotheses on a register, for `d = 2^k - 1`, in a form that can be checked by
computation: `f` has length `d` and constant coefficient `1`; the first `d` powers of `t` are the
unit vectors; the orbit of `1` has length exactly `2^d - 1` (one pass on encoded states); and
`c = t^κ` (certified by `t^(2^d - 1 - κ) c = 1`) satisfies `t c + c = t^h`. -/
structure RegisterOK (k : Nat) (f c : List Bool) (κ : Nat) : Prop where
  len_f : f.length = 2 ^ k - 1
  head_f : f.head? = some true
  units : ∀ j : Nat, j < 2 ^ k - 1 → iterF f j (unitv (2 ^ k - 1) 0) = unitv (2 ^ k - 1) j
  orbit : orbitN (2 ^ k - 1) (toNat f) (2 ^ (2 ^ k - 1) - 2) (stepN (2 ^ k - 1) (toNat f) 1) = true
  len_c : c.length = 2 ^ k - 1
  kappa_le : κ ≤ 2 ^ (2 ^ k - 1) - 1
  cert_c : iterF f (2 ^ (2 ^ k - 1) - 1 - κ) c = unitv (2 ^ k - 1) 0
  base : vxor (stepF f c) c = iterF f (2 ^ (k - 1)) (unitv (2 ^ k - 1) 0)

/-- The orbit of `1` has length exactly `Q = 2^d - 1`. -/
theorem RegisterOK.orbit_list {k : Nat} {f c : List Bool} {κ : Nat} (H : RegisterOK k f c κ)
    (hk : 1 ≤ k) :
    1 ≤ 2 ^ (2 ^ k - 1) - 1 ∧
    iterF f (2 ^ (2 ^ k - 1) - 1) (unitv (2 ^ k - 1) 0) = unitv (2 ^ k - 1) 0
      ∧ ∀ t : Nat, 0 < t → t < 2 ^ (2 ^ k - 1) - 1 →
          iterF f t (unitv (2 ^ k - 1) 0) ≠ unitv (2 ^ k - 1) 0 := by
  have hk2 : 2 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) hk; simpa using this
  have hpos : f ≠ [] := by
    intro h0; have := H.len_f; rw [h0] at this; simp at this; omega
  have h2 : 2 ≤ 2 ^ (2 ^ k - 1) := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ 2 ^ k - 1 by omega)
    simpa using this
  have horb := H.orbit
  rw [← H.len_f] at horb
  have := orbit_of_orbitN f hpos _ horb
  rw [H.len_f] at this
  have e : 2 ^ (2 ^ k - 1) - 2 + 1 = 2 ^ (2 ^ k - 1) - 1 := by omega
  rw [e] at this
  exact ⟨by omega, this⟩

/-- The field data of a register that passes the checks. -/
def regData (k : Nat) (hk : 1 ≤ k) (f c : List Bool) (κ : Nat) (H : RegisterOK k f c κ) :
    PrimData k where
  v := fun j => iterF f j (unitv (2 ^ k - 1) 0)
  kappa := κ
  U := adjF f
  len_v := by
    intro j
    have hpos : f ≠ [] := by
      intro h0; have := H.head_f; simp [h0] at this
    rw [len_iterF f hpos j _ (by rw [length_unitv, H.len_f]), H.len_f]
  unit_v := H.units
  v_eq_iff := by
    obtain ⟨hQ, hper, hno⟩ := H.orbit_list hk
    have hlf := H.len_f
    have hhf := H.head_f
    cases f with
    | nil => simp at hhf
    | cons f0 f' =>
      simp only [List.head?_cons, Option.some.injEq] at hhf
      subst hhf
      have hd : 2 ^ k - 1 = f'.length + 1 := by simpa using hlf.symm
      intro a b
      exact iterF_eq_iff f' _ (2 ^ (2 ^ k - 1) - 1) (by omega) (by rw [length_unitv, hd])
        hper hno a b
  rec_v := by
    obtain ⟨hQ, hper, hno⟩ := H.orbit_list hk
    obtain ⟨hlf, hhf, _, _, hlc, hκ, hcert, hbase⟩ := H
    cases f with
    | nil => simp at hhf
    | cons f0 f' =>
      simp only [List.head?_cons, Option.some.injEq] at hhf
      subst hhf
      have hd : 2 ^ k - 1 = f'.length + 1 := by simpa using hlf.symm
      -- `c = t^κ`
      have hc : iterF (true :: f') κ (unitv (2 ^ k - 1) 0) = c := by
        apply inj_iterF f' (2 ^ (2 ^ k - 1) - 1 - κ) _ _
          (by rw [len_iterF _ (by simp) _ _ (by rw [length_unitv, hlf]), ← hd, hlf])
          (by rw [hlc, hd])
        rw [← iterF_add, hcert]
        have e : κ + (2 ^ (2 ^ k - 1) - 1 - κ) = 2 ^ (2 ^ k - 1) - 1 := by omega
        rw [e, hper]
      apply rec_of_base (true :: f') _ κ _ (by simp) (by rw [length_unitv, hlf])
      rw [iterF_succ, hc]
      exact hbase
  len_U := by
    intro ξ hξ
    have hk2 : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) hk; simpa using this
    rw [len_adjF f ξ (by intro h0; simp [h0] at hξ; omega), hξ]
  inj_U := by
    intro ξ ξ' hξ hξ' h
    have hk2 : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) hk; simpa using this
    have hhf := H.head_f
    cases f with
    | nil => simp at hhf
    | cons f0 f' =>
      simp only [List.head?_cons, Option.some.injEq] at hhf
      subst hhf
      exact inj_adjF f' ξ ξ' (by omega) (by intro h0; simp [h0] at hξ; omega) h
  adj_U := by
    intro j ξ hξ
    have hk2 : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) hk; simpa using this
    have hpos : f ≠ [] := by
      intro h0; have := H.head_f; simp [h0] at this
    show bdot (iterF f (j + 1) _) ξ = bdot (iterF f j _) (adjF f ξ)
    rw [iterF_succ]
    exact adj_stepF f _ ξ (by rw [H.len_f, hξ])
      (by rw [len_iterF f hpos j _ (by rw [length_unitv, H.len_f]), H.len_f, hξ])
      (by intro h0; simp [h0] at hξ; omega)

end OLH
