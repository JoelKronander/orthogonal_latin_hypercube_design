import RuleLatin
/-!
# Doubling: from `n` runs and `k` columns to `2n` runs and `2k` columns

Columns are functions on the runs `0, ..., n-1`.  A column `x` comes with a column of signs `s`.

Hypotheses (`AdjF n P D`), with `X`, `S` the columns and sign columns of `P` and `Y`, `T` those of `D`:
* `X` and `Y` are orthogonal Latin hypercubes with `n` runs (`LatinF`, and `dotF = 0` for different
  columns);
* the entries of `S` and `T` are `±1`, and their columns are mutually orthogonal;
* `S` splits `X` and `T` splits `Y` (`SplitsF`): two runs with the same sign never carry opposite
  entries;
* `Xᵀ T = Sᵀ Y`.

Step (`dstep`, `adjF_step`): the columns `(x + n s ; x - n s)` with signs `(s ; s)` for `(x, s)` in
`P`, and `(y - n t ; -y - n t)` with signs `(t ; -t)` for `(y, t)` in `D`, form with the columns
`(y - n t ; y + n t)`, signs `(t ; t)`, and `(x + n s ; -x + n s)`, signs `(s ; -s)`, a pair that
satisfies the hypotheses for `2n` runs.  In matrices:

    X' = [ X + nS    Y - nT ]   S' = [ S   T ]   Y' = [ Y - nT    X + nS ]   T' = [ T   S ]
         [ X - nS   -Y - nT ]        [ S  -T ]        [ Y + nT   -X + nS ]        [ T  -S ]

* `doubling`: `t` steps give an orthogonal Latin hypercube with `2^t n` runs and `2^t K` columns.
* `half_columns_doubling`: from the column `(1, -1)` of two runs, `2^(t+1)` runs and `2^t` columns.

Core Lean 4 only.
-/
namespace OLH

/-! ## Designs given by column functions -/

/-- The design with the runs `0, ..., n-1` whose columns are the functions `cols`. -/
def fdesign (n : Nat) (cols : List (Nat → Int)) : List (List Int) :=
  (List.range n).map (fun i => cols.map (fun c => c i))

theorem col_fdesign (n : Nat) (cols : List (Nat → Int)) (j : Nat) (hj : j < cols.length) :
    col (fdesign n cols) j = (List.range n).map cols[j] := by
  unfold col fdesign
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp [List.getD_eq_getElem?_getD, hj]

/-- `v` is one of the levels `-(N-1), -(N-3), ..., N-1`. -/
def IsLevel (N : Nat) (v : Int) : Prop := -(N : Int) < v ∧ v < (N : Int) ∧ (v + N) % 2 = 1

/-- A function on `0, ..., N-1` that is injective and takes levels as values is a rearrangement
of the levels. -/
theorem perm_levels_of_inj (N : Nat) (f : Nat → Int) (hlev : ∀ i, i < N → IsLevel N (f i))
    (hinj : ∀ i, i < N → ∀ j, j < N → f i = f j → i = j) :
    ((List.range N).map f).Perm (levels N) := by
  have hg : ∀ i, i < N → ((f i + N - 1) / 2).toNat < N
      ∧ f i = 2 * (((f i + N - 1) / 2).toNat : Int) - ((N : Int) - 1) := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hlev i hi
    have h0 : 0 ≤ (f i + N - 1) / 2 := by omega
    have e : (((f i + N - 1) / 2).toNat : Int) = (f i + N - 1) / 2 := Int.toNat_of_nonneg h0
    constructor
    · omega
    · rw [e]; omega
  have hp : ((List.range N).map (fun i => ((f i + N - 1) / 2).toNat)).Perm (List.range N) :=
    perm_map_of_inj (List.range N) _ List.nodup_range
      (fun x hx => List.mem_range.mpr (hg x (List.mem_range.mp hx)).1)
      (fun x hx y hy hxy => by
        have hx' := List.mem_range.mp hx
        have hy' := List.mem_range.mp hy
        apply hinj x hx' y hy'
        have hxy' : ((f x + N - 1) / 2).toNat = ((f y + N - 1) / 2).toNat := hxy
        rw [(hg x hx').2, (hg y hy').2, hxy'])
  have e : (List.range N).map f
      = ((List.range N).map (fun i => ((f i + N - 1) / 2).toNat)).map
          (fun (i : Nat) => 2 * (i : Int) - ((N : Int) - 1)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun i hi => (hg i (List.mem_range.mp hi)).2)
  rw [e]
  exact hp.map _

/-! ## Columns with a column of signs -/

/-- A column and a column of signs, as functions on the runs. -/
abbrev SCol := (Nat → Int) × (Nat → Int)

/-- The inner product over the runs `0, ..., n-1`. -/
def dotF (n : Nat) (f g : Nat → Int) : Int := lsum ((List.range n).map (fun i => f i * g i))

/-- Every entry is `1` or `-1`. -/
def Sgn (n : Nat) (s : Nat → Int) : Prop := ∀ i, i < n → s i = 1 ∨ s i = -1

/-- The entries are levels of `n` runs, each once. -/
def LatinF (n : Nat) (x : Nat → Int) : Prop :=
  (∀ i, i < n → IsLevel n (x i)) ∧ ∀ i, i < n → ∀ j, j < n → x i = x j → i = j

/-- `s` splits `x`: two runs with the same sign never carry opposite entries.  For a column of an
even number of runs this says that the runs with sign `+1` carry exactly one of `l`, `-l` for every
level `l > 0`. -/
def SplitsF (n : Nat) (x s : Nat → Int) : Prop :=
  ∀ i, i < n → ∀ j, j < n → s i = s j → x i + x j ≠ 0

/-- Every column is Latin with a column of signs that splits it; different columns are orthogonal,
and so are their columns of signs. -/
def GoodF (n : Nat) (P : List SCol) : Prop :=
  (∀ c ∈ P, LatinF n c.1 ∧ Sgn n c.2 ∧ SplitsF n c.1 c.2)
    ∧ P.Pairwise (fun c c' => dotF n c.1 c'.1 = 0 ∧ dotF n c.2 c'.2 = 0)

/-- The hypotheses of the doubling step: `X = P.map fst`, `S = P.map snd`, `Y = D.map fst`,
`T = D.map snd`, and `Xᵀ T = Sᵀ Y`. -/
def AdjF (n : Nat) (P D : List SCol) : Prop :=
  GoodF n P ∧ GoodF n D ∧ ∀ c ∈ P, ∀ d ∈ D, dotF n c.1 d.2 = dotF n c.2 d.1

/-- `f` on the runs `0, ..., n-1` and `g` on the runs `n, ..., 2n-1`. -/
def glue (n : Nat) (f g : Nat → Int) : Nat → Int := fun i => if i < n then f i else g (i - n)

/-- `(x + C s ; x - C s)` with the signs `(s ; s)`. -/
def top1 (C : Int) (n : Nat) (c : SCol) : SCol :=
  (glue n (fun i => c.1 i + C * c.2 i) (fun i => c.1 i - C * c.2 i), glue n c.2 c.2)

/-- `(y - C t ; -y - C t)` with the signs `(t ; -t)`. -/
def bot2 (C : Int) (n : Nat) (d : SCol) : SCol :=
  (glue n (fun i => d.1 i - C * d.2 i) (fun i => - d.1 i - C * d.2 i), glue n d.2 (fun i => - d.2 i))

/-- The columns for twice as many runs. -/
def dstep (C : Int) (n : Nat) (P D : List SCol) : List SCol :=
  P.map (top1 C n) ++ D.map (bot2 C n)

theorem glue_lt (n : Nat) (f g : Nat → Int) (i : Nat) (h : i < n) : glue n f g i = f i := by
  simp [glue, h]

theorem glue_add (n : Nat) (f g : Nat → Int) (i : Nat) : glue n f g (n + i) = g i := by
  have h : ¬ (n + i < n) := by omega
  simp [glue, h]

theorem forall_double (n : Nat) (p : Nat → Prop) (h1 : ∀ i, i < n → p i)
    (h2 : ∀ i, i < n → p (n + i)) : ∀ i, i < n + n → p i := by
  intro i hi
  by_cases h : i < n
  · exact h1 i h
  · have e : i = n + (i - n) := by omega
    rw [e]; exact h2 (i - n) (by omega)

/-! ## Inner products -/

theorem dotF_glue (n : Nat) (f g f' g' : Nat → Int) :
    dotF (n + n) (glue n f g) (glue n f' g') = dotF n f f' + dotF n g g' := by
  unfold dotF
  rw [List.range_add, List.map_append, lsum_append, List.map_map]
  congr 1
  · exact lsum_map_congr _ _ _ (fun i hi => by
      rw [glue_lt n f g i (List.mem_range.mp hi), glue_lt n f' g' i (List.mem_range.mp hi)])
  · exact lsum_map_congr _ _ _ (fun i _ => by
      show glue n f g (n + i) * glue n f' g' (n + i) = g i * g' i
      rw [glue_add, glue_add])

theorem dotF_lin (n : Nat) (a b a' b' : Int) (x s x' s' : Nat → Int) :
    dotF n (fun i => a * x i + b * s i) (fun i => a' * x' i + b' * s' i)
      = a * a' * dotF n x x' + a * b' * dotF n x s' + b * a' * dotF n s x' + b * b' * dotF n s s' := by
  unfold dotF
  rw [← lsum_map_mul_left, ← lsum_map_mul_left, ← lsum_map_mul_left, ← lsum_map_mul_left,
    ← lsum_map_add, ← lsum_map_add, ← lsum_map_add]
  exact lsum_map_congr _ _ _ (fun i _ => by grind)

theorem dotF_congr (n : Nat) (f g f' g' : Nat → Int) (hf : ∀ i, f i = f' i) (hg : ∀ i, g i = g' i) :
    dotF n f g = dotF n f' g' := by
  have e1 : f = f' := funext hf
  have e2 : g = g' := funext hg
  rw [e1, e2]


/-! ## Arithmetic of levels: `v`, `v'` levels of `n` runs, `e`, `e'` signs, `C = ±n` -/

theorem lvl_add (n : Nat) (v e C : Int) (hC : C = n ∨ C = -n) (he : e = 1 ∨ e = -1)
    (hv : IsLevel n v) : IsLevel (n + n) (v + C * e) := by
  obtain ⟨h1, h2, h3⟩ := hv
  unfold IsLevel
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> omega

theorem lvl_sub (n : Nat) (v e C : Int) (hC : C = n ∨ C = -n) (he : e = 1 ∨ e = -1)
    (hv : IsLevel n v) : IsLevel (n + n) (v - C * e) := by
  obtain ⟨h1, h2, h3⟩ := hv
  unfold IsLevel
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> omega

theorem lvl_neg_sub (n : Nat) (v e C : Int) (hC : C = n ∨ C = -n) (he : e = 1 ∨ e = -1)
    (hv : IsLevel n v) : IsLevel (n + n) (-v - C * e) := by
  obtain ⟨h1, h2, h3⟩ := hv
  unfold IsLevel
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> omega

theorem inj_add_add (n : Nat) (v v' e e' C : Int) (hC : C = n ∨ C = -n) (he : e = 1 ∨ e = -1)
    (he' : e' = 1 ∨ e' = -1) (hv : IsLevel n v) (hv' : IsLevel n v')
    (h : v + C * e = v' + C * e') : v = v' := by
  obtain ⟨h1, h2, _⟩ := hv
  obtain ⟨h1', h2', _⟩ := hv'
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega

theorem inj_sub_sub (n : Nat) (v v' e e' C : Int) (hC : C = n ∨ C = -n) (he : e = 1 ∨ e = -1)
    (he' : e' = 1 ∨ e' = -1) (hv : IsLevel n v) (hv' : IsLevel n v')
    (h : v - C * e = v' - C * e') : v = v' := by
  obtain ⟨h1, h2, _⟩ := hv
  obtain ⟨h1', h2', _⟩ := hv'
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega

theorem inj_neg_neg (n : Nat) (v v' e e' C : Int) (hC : C = n ∨ C = -n) (he : e = 1 ∨ e = -1)
    (he' : e' = 1 ∨ e' = -1) (hv : IsLevel n v) (hv' : IsLevel n v')
    (h : -v - C * e = -v' - C * e') : v = v' := by
  obtain ⟨h1, h2, _⟩ := hv
  obtain ⟨h1', h2', _⟩ := hv'
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega

/-- `v + C e = v' - C e'` forces `v = v'` and opposite signs. -/
theorem inj_add_sub (n : Nat) (v v' e e' C : Int) (hC : C = n ∨ C = -n)
    (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (hv : IsLevel n v) (hv' : IsLevel n v')
    (h : v + C * e = v' - C * e') : v = v' ∧ e ≠ e' := by
  obtain ⟨h1, h2, _⟩ := hv
  obtain ⟨h1', h2', _⟩ := hv'
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;> omega

/-- `v - C e = -v' - C e'` forces `v + v' = 0` and equal signs. -/
theorem inj_sub_neg (n : Nat) (v v' e e' C : Int) (hC : C = n ∨ C = -n)
    (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (hv : IsLevel n v) (hv' : IsLevel n v')
    (h : v - C * e = -v' - C * e') : v + v' = 0 ∧ e = e' := by
  obtain ⟨h1, h2, _⟩ := hv
  obtain ⟨h1', h2', _⟩ := hv'
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;> omega

theorem ne_add_add (n : Nat) (v v' e C : Int) (hC : C = n ∨ C = -n) (he : e = 1 ∨ e = -1)
    (hv : IsLevel n v) (hv' : IsLevel n v') : v + C * e + (v' + C * e) ≠ 0 := by
  obtain ⟨h1, h2, _⟩ := hv
  obtain ⟨h1', h2', _⟩ := hv'
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> omega

theorem ne_sub_sub (n : Nat) (v v' e C : Int) (hC : C = n ∨ C = -n) (he : e = 1 ∨ e = -1)
    (hv : IsLevel n v) (hv' : IsLevel n v') : v - C * e + (v' - C * e) ≠ 0 := by
  obtain ⟨h1, h2, _⟩ := hv
  obtain ⟨h1', h2', _⟩ := hv'
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> omega

theorem ne_neg_neg (n : Nat) (v v' e C : Int) (hC : C = n ∨ C = -n) (he : e = 1 ∨ e = -1)
    (hv : IsLevel n v) (hv' : IsLevel n v') : -v - C * e + (-v' - C * e) ≠ 0 := by
  obtain ⟨h1, h2, _⟩ := hv
  obtain ⟨h1', h2', _⟩ := hv'
  rcases hC with rfl | rfl <;> rcases he with rfl | rfl <;> omega

/-! ## Gluing two halves -/

theorem sgn_glue (n : Nat) (u w : Nat → Int) (hu : Sgn n u) (hw : Sgn n w) :
    Sgn (n + n) (glue n u w) := by
  apply forall_double
  · intro i hi; rw [glue_lt n u w i hi]; exact hu i hi
  · intro i hi; rw [glue_add]; exact hw i hi

theorem latin_glue (n : Nat) (f g : Nat → Int)
    (hf : ∀ i, i < n → IsLevel (n + n) (f i)) (hg : ∀ i, i < n → IsLevel (n + n) (g i))
    (hff : ∀ i, i < n → ∀ j, j < n → f i = f j → i = j)
    (hgg : ∀ i, i < n → ∀ j, j < n → g i = g j → i = j)
    (hfg : ∀ i, i < n → ∀ j, j < n → f i ≠ g j) : LatinF (n + n) (glue n f g) := by
  refine ⟨?_, ?_⟩
  · apply forall_double
    · intro i hi; rw [glue_lt n f g i hi]; exact hf i hi
    · intro i hi; rw [glue_add]; exact hg i hi
  · apply forall_double
    · intro i hi
      apply forall_double
      · intro j hj h
        rw [glue_lt n f g i hi, glue_lt n f g j hj] at h
        exact hff i hi j hj h
      · intro j hj h
        rw [glue_lt n f g i hi, glue_add] at h
        exact absurd h (hfg i hi j hj)
    · intro i hi
      apply forall_double
      · intro j hj h
        rw [glue_add, glue_lt n f g j hj] at h
        exact absurd h.symm (hfg j hj i hi)
      · intro j hj h
        rw [glue_add, glue_add] at h
        have := hgg i hi j hj h
        omega

theorem splits_glue (n : Nat) (f g u w : Nat → Int)
    (h1 : ∀ i, i < n → ∀ j, j < n → u i = u j → f i + f j ≠ 0)
    (h2 : ∀ i, i < n → ∀ j, j < n → w i = w j → g i + g j ≠ 0)
    (h3 : ∀ i, i < n → ∀ j, j < n → u i = w j → f i + g j ≠ 0) :
    SplitsF (n + n) (glue n f g) (glue n u w) := by
  apply forall_double
  · intro i hi
    apply forall_double
    · intro j hj h
      rw [glue_lt n u w i hi, glue_lt n u w j hj] at h
      rw [glue_lt n f g i hi, glue_lt n f g j hj]
      exact h1 i hi j hj h
    · intro j hj h
      rw [glue_lt n u w i hi, glue_add] at h
      rw [glue_lt n f g i hi, glue_add]
      exact h3 i hi j hj h
  · intro i hi
    apply forall_double
    · intro j hj h
      rw [glue_add, glue_lt n u w j hj] at h
      rw [glue_add, glue_lt n f g j hj]
      have := h3 j hj i hi h.symm
      omega
    · intro j hj h
      rw [glue_add, glue_add] at h
      rw [glue_add, glue_add]
      exact h2 i hi j hj h

/-! ## The two kinds of new columns -/

theorem good_top1 (C : Int) (n : Nat) (hC : C = n ∨ C = -n) (c : SCol)
    (hx : LatinF n c.1) (hs : Sgn n c.2) (hsp : SplitsF n c.1 c.2) :
    LatinF (n + n) (top1 C n c).1 ∧ Sgn (n + n) (top1 C n c).2
      ∧ SplitsF (n + n) (top1 C n c).1 (top1 C n c).2 := by
  refine ⟨?_, sgn_glue n _ _ hs hs, ?_⟩
  · show LatinF (n + n) (glue n (fun i => c.1 i + C * c.2 i) (fun i => c.1 i - C * c.2 i))
    apply latin_glue
    · exact fun i hi => lvl_add n _ _ C hC (hs i hi) (hx.1 i hi)
    · exact fun i hi => lvl_sub n _ _ C hC (hs i hi) (hx.1 i hi)
    · exact fun i hi j hj h =>
        hx.2 i hi j hj (inj_add_add n _ _ _ _ C hC (hs i hi) (hs j hj) (hx.1 i hi) (hx.1 j hj) h)
    · exact fun i hi j hj h =>
        hx.2 i hi j hj (inj_sub_sub n _ _ _ _ C hC (hs i hi) (hs j hj) (hx.1 i hi) (hx.1 j hj) h)
    · intro i hi j hj h
      have := inj_add_sub n _ _ _ _ C hC (hs i hi) (hs j hj) (hx.1 i hi) (hx.1 j hj) h
      have e := hx.2 i hi j hj this.1
      subst e
      exact this.2 rfl
  · show SplitsF (n + n) (glue n (fun i => c.1 i + C * c.2 i) (fun i => c.1 i - C * c.2 i))
      (glue n c.2 c.2)
    apply splits_glue
    · intro i hi j hj h
      show c.1 i + C * c.2 i + (c.1 j + C * c.2 j) ≠ 0
      rw [← h]
      exact ne_add_add n _ _ _ C hC (hs i hi) (hx.1 i hi) (hx.1 j hj)
    · intro i hi j hj h
      show c.1 i - C * c.2 i + (c.1 j - C * c.2 j) ≠ 0
      rw [← h]
      exact ne_sub_sub n _ _ _ C hC (hs i hi) (hx.1 i hi) (hx.1 j hj)
    · intro i hi j hj h
      show c.1 i + C * c.2 i + (c.1 j - C * c.2 j) ≠ 0
      rw [← h]
      have := hsp i hi j hj h
      omega

theorem good_bot2 (C : Int) (n : Nat) (hC : C = n ∨ C = -n) (d : SCol)
    (hy : LatinF n d.1) (ht : Sgn n d.2) (hsp : SplitsF n d.1 d.2) :
    LatinF (n + n) (bot2 C n d).1 ∧ Sgn (n + n) (bot2 C n d).2
      ∧ SplitsF (n + n) (bot2 C n d).1 (bot2 C n d).2 := by
  have hnt : Sgn n (fun i => - d.2 i) := fun i hi => by
    rcases ht i hi with h | h <;> simp [h]
  refine ⟨?_, sgn_glue n _ _ ht hnt, ?_⟩
  · show LatinF (n + n) (glue n (fun i => d.1 i - C * d.2 i) (fun i => - d.1 i - C * d.2 i))
    apply latin_glue
    · exact fun i hi => lvl_sub n _ _ C hC (ht i hi) (hy.1 i hi)
    · exact fun i hi => lvl_neg_sub n _ _ C hC (ht i hi) (hy.1 i hi)
    · exact fun i hi j hj h =>
        hy.2 i hi j hj (inj_sub_sub n _ _ _ _ C hC (ht i hi) (ht j hj) (hy.1 i hi) (hy.1 j hj) h)
    · exact fun i hi j hj h =>
        hy.2 i hi j hj (inj_neg_neg n _ _ _ _ C hC (ht i hi) (ht j hj) (hy.1 i hi) (hy.1 j hj) h)
    · intro i hi j hj h
      have := inj_sub_neg n _ _ _ _ C hC (ht i hi) (ht j hj) (hy.1 i hi) (hy.1 j hj) h
      exact hsp i hi j hj this.2 this.1
  · show SplitsF (n + n) (glue n (fun i => d.1 i - C * d.2 i) (fun i => - d.1 i - C * d.2 i))
      (glue n d.2 (fun i => - d.2 i))
    apply splits_glue
    · intro i hi j hj h
      show d.1 i - C * d.2 i + (d.1 j - C * d.2 j) ≠ 0
      rw [← h]
      exact ne_sub_sub n _ _ _ C hC (ht i hi) (hy.1 i hi) (hy.1 j hj)
    · intro i hi j hj h
      have h0 : - d.2 i = - d.2 j := h
      have h' : d.2 i = d.2 j := by omega
      show -d.1 i - C * d.2 i + (-d.1 j - C * d.2 j) ≠ 0
      rw [← h']
      exact ne_neg_neg n _ _ _ C hC (ht i hi) (hy.1 i hi) (hy.1 j hj)
    · intro i hi j hj h
      have h' : d.2 i = - d.2 j := h
      show d.1 i - C * d.2 i + (-d.1 j - C * d.2 j) ≠ 0
      intro h0
      have hij : i ≠ j := by
        intro e
        subst e
        rcases ht i hi with h1 | h1 <;> omega
      have hne : d.1 i ≠ d.1 j := fun e => hij (hy.2 i hi j hj e)
      rw [h'] at h0
      have e2 : C * -d.2 j = -(C * d.2 j) := Int.mul_neg _ _
      rw [e2] at h0
      omega


/-! ## Inner products of the new columns -/

/-- `a x + b s` for a column `x` with its column of signs `s`. -/
def lc (a b : Int) (c : SCol) : Nat → Int := fun i => a * c.1 i + b * c.2 i

theorem dotF_lc (n : Nat) (a b a' b' : Int) (c c' : SCol) :
    dotF n (lc a b c) (lc a' b' c')
      = a * a' * dotF n c.1 c'.1 + a * b' * dotF n c.1 c'.2 + b * a' * dotF n c.2 c'.1
        + b * b' * dotF n c.2 c'.2 := dotF_lin n a b a' b' c.1 c.2 c'.1 c'.2

theorem dotF_comm (n : Nat) (f g : Nat → Int) : dotF n f g = dotF n g f := by
  unfold dotF
  exact lsum_map_congr _ _ _ (fun i _ => Int.mul_comm _ _)

theorem top1_fst (C : Int) (n : Nat) (c : SCol) :
    (top1 C n c).1 = glue n (lc 1 C c) (lc 1 (-C) c) := by
  show glue n (fun i => c.1 i + C * c.2 i) (fun i => c.1 i - C * c.2 i) = _
  congr 1
  · funext i; show c.1 i + C * c.2 i = 1 * c.1 i + C * c.2 i; omega
  · funext i; show c.1 i - C * c.2 i = 1 * c.1 i + -C * c.2 i; rw [Int.neg_mul]; omega

theorem top1_snd (C : Int) (n : Nat) (c : SCol) :
    (top1 C n c).2 = glue n (lc 0 1 c) (lc 0 1 c) := by
  show glue n c.2 c.2 = _
  congr 1 <;> funext i <;> show c.2 i = 0 * c.1 i + 1 * c.2 i <;> omega

theorem bot2_fst (C : Int) (n : Nat) (d : SCol) :
    (bot2 C n d).1 = glue n (lc 1 (-C) d) (lc (-1) (-C) d) := by
  show glue n (fun i => d.1 i - C * d.2 i) (fun i => - d.1 i - C * d.2 i) = _
  congr 1
  · funext i; show d.1 i - C * d.2 i = 1 * d.1 i + -C * d.2 i; rw [Int.neg_mul]; omega
  · funext i; show - d.1 i - C * d.2 i = -1 * d.1 i + -C * d.2 i; rw [Int.neg_mul C (d.2 i)]; omega

theorem bot2_snd (C : Int) (n : Nat) (d : SCol) :
    (bot2 C n d).2 = glue n (lc 0 1 d) (lc 0 (-1) d) := by
  show glue n d.2 (fun i => - d.2 i) = _
  congr 1
  · funext i; show d.2 i = 0 * d.1 i + 1 * d.2 i; omega
  · funext i; show - d.2 i = 0 * d.1 i + -1 * d.2 i; omega

/-! ## The step -/

theorem goodF_step (C : Int) (n : Nat) (hC : C = n ∨ C = -n) (P D : List SCol)
    (hP : GoodF n P) (hD : GoodF n D)
    (hadj : ∀ c ∈ P, ∀ d ∈ D, dotF n c.1 d.2 = dotF n c.2 d.1) :
    GoodF (n + n) (dstep C n P D) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨h1, h2, h3⟩ := hP.1 c0 h0
      exact good_top1 C n hC c0 h1 h2 h3
    · obtain ⟨c0, h0, rfl⟩ := List.mem_map.mp hc
      obtain ⟨h1, h2, h3⟩ := hD.1 c0 h0
      exact good_bot2 C n hC c0 h1 h2 h3
  · unfold dstep
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine hP.2.imp (fun {c c'} h => ⟨?_, ?_⟩)
      · rw [top1_fst, top1_fst, dotF_glue, dotF_lc, dotF_lc, h.1, h.2]
        grind
      · rw [top1_snd, top1_snd, dotF_glue, dotF_lc, h.2]
        grind
    · rw [List.pairwise_map]
      refine hD.2.imp (fun {c c'} h => ⟨?_, ?_⟩)
      · rw [bot2_fst, bot2_fst, dotF_glue, dotF_lc, dotF_lc, h.1, h.2]
        grind
      · rw [bot2_snd, bot2_snd, dotF_glue, dotF_lc, dotF_lc, h.2]
        grind
    · intro a ha b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
      have e := hadj c hc d hd
      refine ⟨?_, ?_⟩
      · rw [top1_fst, bot2_fst, dotF_glue, dotF_lc, dotF_lc, e]
        grind
      · rw [top1_snd, bot2_snd, dotF_glue, dotF_lc, dotF_lc]
        grind

/-- **The doubling step.**  If `(P, D)` satisfies the hypotheses for `n` runs, the new columns
satisfy them for `2n` runs. -/
theorem adjF_step (n : Nat) (P D : List SCol) (h : AdjF n P D) :
    AdjF (n + n) (dstep n n P D) (dstep (-(n : Int)) n D P) := by
  obtain ⟨hP, hD, hadj⟩ := h
  have hadj' : ∀ d ∈ D, ∀ c ∈ P, dotF n d.1 c.2 = dotF n d.2 c.1 := fun d hd c hc => by
    rw [dotF_comm n d.1 c.2, dotF_comm n d.2 c.1]
    exact (hadj c hc d hd).symm
  refine ⟨goodF_step n n (Or.inl rfl) P D hP hD hadj,
    goodF_step (-(n : Int)) n (Or.inr rfl) D P hD hP hadj', ?_⟩
  intro X hX Y hY
  rcases List.mem_append.mp hX with hX | hX <;> rcases List.mem_append.mp hY with hY | hY
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hX
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hY
    have e := hadj c hc d hd
    rw [top1_fst, top1_snd, top1_fst, top1_snd, dotF_glue, dotF_glue, dotF_lc, dotF_lc, dotF_lc,
      dotF_lc, e]
    grind
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hX
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hY
    rw [top1_fst, top1_snd, bot2_fst, bot2_snd, dotF_glue, dotF_glue, dotF_lc, dotF_lc, dotF_lc,
      dotF_lc]
    grind
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hX
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hY
    rw [bot2_fst, bot2_snd, top1_fst, top1_snd, dotF_glue, dotF_glue, dotF_lc, dotF_lc, dotF_lc,
      dotF_lc]
    grind
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hX
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hY
    have e := hadj' d hd c hc
    rw [bot2_fst, bot2_snd, bot2_fst, bot2_snd, dotF_glue, dotF_glue, dotF_lc, dotF_lc, dotF_lc,
      dotF_lc, e]
    grind

/-- `t` steps. -/
def diter : Nat → Nat → List SCol × List SCol → List SCol × List SCol
  | 0, _, PD => PD
  | t + 1, n, PD => diter t (n + n) (dstep n n PD.1 PD.2, dstep (-(n : Int)) n PD.2 PD.1)

theorem adjF_iter : ∀ (t n : Nat) (P D : List SCol), AdjF n P D →
    AdjF (2 ^ t * n) (diter t n (P, D)).1 (diter t n (P, D)).2
  | 0, n, P, D, h => by
      show AdjF (2 ^ 0 * n) P D
      rw [Nat.pow_zero, Nat.one_mul]
      exact h
  | t + 1, n, P, D, h => by
      have := adjF_iter t (n + n) _ _ (adjF_step n P D h)
      have e : 2 ^ (t + 1) * n = 2 ^ t * (n + n) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.two_mul]
      rw [e]
      exact this

theorem length_dstep (C : Int) (n : Nat) (P D : List SCol) :
    (dstep C n P D).length = P.length + D.length := by
  simp [dstep]

theorem length_diter : ∀ (t n K : Nat) (P D : List SCol), P.length = K → D.length = K →
    (diter t n (P, D)).1.length = 2 ^ t * K ∧ (diter t n (P, D)).2.length = 2 ^ t * K
  | 0, _, _, _, _, h1, h2 => by simp [diter, h1, h2]
  | t + 1, n, K, P, D, h1, h2 => by
      have := length_diter t (n + n) (2 * K) (dstep n n P D) (dstep (-(n : Int)) n D P)
        (by rw [length_dstep]; omega) (by rw [length_dstep]; omega)
      have e : 2 ^ (t + 1) * K = 2 ^ t * (2 * K) := by rw [Nat.pow_succ, Nat.mul_assoc]
      rw [e]
      exact this

/-- The columns of a good system form an orthogonal Latin hypercube. -/
theorem goodF_isOLH (n K : Nat) (P : List SCol) (h : GoodF n P) (hK : P.length = K) :
    IsOLH n K (fdesign n (P.map Prod.fst)) := by
  have hlen : (P.map Prod.fst).length = K := by simp [hK]
  refine ⟨by simp [fdesign], ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    simp [hK]
  · intro j hj
    rw [col_fdesign n _ j (by omega)]
    have hc : P[j]'(by omega) ∈ P := List.getElem_mem _
    obtain ⟨⟨h1, h2⟩, _, _⟩ := h.1 _ hc
    simp only [List.getElem_map]
    exact perm_levels_of_inj n _ h1 h2
  · intro i hi j hj hij
    rw [col_fdesign n _ i (by omega), col_fdesign n _ j (by omega), dot_map]
    simp only [List.getElem_map]
    have hp := List.pairwise_iff_getElem.mp h.2
    rcases Nat.lt_or_gt_of_ne hij with h1 | h1
    · exact (hp i j (by omega) (by omega) h1).1
    · have := (hp j i (by omega) (by omega) h1).1
      rw [dotF_comm] at this
      exact this

/-- **Doubling, `t` times.**  From `X`, `Y`, `S`, `T` with `n` runs and `K` columns that satisfy
the hypotheses, an orthogonal Latin hypercube with `2^t n` runs and `2^t K` columns. -/
theorem doubling (n K t : Nat) (P D : List SCol) (h : AdjF n P D) (hP : P.length = K)
    (hD : D.length = K) :
    ∃ rows : List (List Int), IsOLH (2 ^ t * n) (2 ^ t * K) rows :=
  ⟨_, goodF_isOLH (2 ^ t * n) (2 ^ t * K) _ (adjF_iter t n P D h).1
    (length_diter t n K P D hP hD).1⟩

/-! ## Two runs -/

/-- The column `(1, -1)` with itself as its column of signs. -/
def colTwo : SCol := (fun i => if i = 0 then 1 else -1, fun i => if i = 0 then 1 else -1)

theorem adjF_two : AdjF 2 [colTwo] [colTwo] := by
  have g : GoodF 2 [colTwo] := by
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro c hc
    have e : c = colTwo := by simpa using hc
    subst e
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [colTwo, IsLevel]
    · intro i hi j hj h
      have hi' : i = 0 ∨ i = 1 := by omega
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp [colTwo] at h ⊢
    · intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [colTwo]
    · intro i hi j hj h
      have hi' : i = 0 ∨ i = 1 := by omega
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp [colTwo] at h ⊢
  refine ⟨g, g, ?_⟩
  intro c hc d hd
  have e : c = colTwo := by simpa using hc
  have e' : d = colTwo := by simpa using hd
  rw [e, e']
  exact dotF_comm _ _ _

/-- **`2^(t+1)` runs and `2^t` columns**, by doubling from two runs. -/
theorem half_columns_doubling (t : Nat) :
    ∃ rows : List (List Int), IsOLH (2 ^ t * 2) (2 ^ t) rows := by
  have := doubling 2 1 t [colTwo] [colTwo] adjF_two rfl rfl
  rwa [Nat.mul_one] at this

end OLH
