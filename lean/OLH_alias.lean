import OLH_many

/-!
Second-order aliasing of the designs of Theorem 3.

For columns `ci`, `cj`, `cl` of a design with `n` runs, let `p` be the entrywise product of `cj` and
`cl`.  Every column sums to zero, so the correlation between `ci` and `p` is
`m / sqrt (S * (|p|² − (Σ p)² / n))`, where `m` is the inner product of `ci` and `p` and `S` is the
squared length of a column.  `aliasLe n S c cols` says that 1000 times this correlation is at most `c`
in absolute value for all three columns, and `aliasGe n S c ci cj cl` says that it is at least `c`
for the three given columns.  Both are statements about integers.

The check for all columns is split into one theorem for each column `cj`, to keep each kernel
computation small.

Core Lean 4 only, checked with Lean 4.24.0.  No `sorry`, no `native_decide`.
-/

namespace OLH

/-- Sum of a list of integers. -/
def isum : List Int → Int
  | [] => 0
  | a :: l => a + isum l

/-- Entrywise product of two columns. -/
def mulv : List Int → List Int → List Int
  | a :: l, b :: m => (a * b) :: mulv l m
  | _, _ => []

/-- The columns of a design that is given by its rows. -/
def colsOf (k : Nat) (rows : List (List Int)) : List (List Int) :=
  (List.range k).map (fun j => rows.map (fun r => r.getD j 0))

/-- 1000 · |correlation| ≤ c for the column `ci` against the product `p`. -/
def aliasOne (n S c : Int) (p ci : List Int) : Bool :=
  decide (1000000 * n * (isum (mulv ci p) * isum (mulv ci p))
        ≤ c * c * S * (n * isum (mulv p p) - isum p * isum p))

/-- The same for every column `ci` and every product of the column `cj` with a column `cl`. -/
def aliasRow (n S c : Int) (cols : List (List Int)) (cj : List Int) : Bool :=
  cols.all fun cl => cols.all fun ci => aliasOne n S c (mulv cj cl) ci

/-- 1000 · |correlation| ≤ c for every column against every square and product of columns. -/
def aliasLe (n S c : Int) (cols : List (List Int)) : Bool :=
  cols.all (aliasRow n S c cols)

/-- 1000 · |correlation| ≥ c for the column `ci` against the product of `cj` and `cl`. -/
def aliasGe (n S c : Int) (ci cj cl : List Int) : Bool :=
  decide (c * c * S * (n * isum (mulv (mulv cj cl) (mulv cj cl))
            - isum (mulv cj cl) * isum (mulv cj cl))
        ≤ 1000000 * n * (isum (mulv ci (mulv cj cl)) * isum (mulv ci (mulv cj cl))))

theorem allCons (f : List Int → Bool) (a : List Int) (l : List (List Int))
    (ha : f a = true) (hl : l.all f = true) : (a :: l).all f = true := by
  show (f a && l.all f) = true
  rw [ha, hl]; rfl

def t16_0 : List Int := [-13, 7, 3, -3, 5, -7, -5, -1, -9, -11, 9, -15, 11, 15, 1, 13]
def t16_1 : List Int := [-5, -13, 7, 3, -3, 5, -7, 15, -1, -9, -11, 9, -15, 11, 1, 13]
def t16_2 : List Int := [-7, -5, -13, 7, 3, -3, 5, 11, 15, -1, -9, -11, 9, -15, 1, 13]
def t16_3 : List Int := [5, -7, -5, -13, 7, 3, -3, -15, 11, 15, -1, -9, -11, 9, 1, 13]
def t16_4 : List Int := [-3, 5, -7, -5, -13, 7, 3, 9, -15, 11, 15, -1, -9, -11, 1, 13]
def t16_5 : List Int := [3, -3, 5, -7, -5, -13, 7, -11, 9, -15, 11, 15, -1, -9, 1, 13]
def t16_6 : List Int := [7, 3, -3, 5, -7, -5, -13, -9, -11, 9, -15, 11, 15, -1, 1, 13]
def t16_7 : List Int := [1, -15, -11, 15, -9, 11, 9, -13, -5, -7, 5, -3, 3, 7, 13, -1]
def t16_8 : List Int := [9, 1, -15, -11, 15, -9, 11, 7, -13, -5, -7, 5, -3, 3, 13, -1]
def t16_9 : List Int := [11, 9, 1, -15, -11, 15, -9, 3, 7, -13, -5, -7, 5, -3, 13, -1]
def t16_10 : List Int := [-9, 11, 9, 1, -15, -11, 15, -3, 3, 7, -13, -5, -7, 5, 13, -1]
def t16_11 : List Int := [15, -9, 11, 9, 1, -15, -11, 5, -3, 3, 7, -13, -5, -7, 13, -1]
def t16_12 : List Int := [-11, 15, -9, 11, 9, 1, -15, -7, 5, -3, 3, 7, -13, -5, 13, -1]
def t16_13 : List Int := [-15, -11, 15, -9, 11, 9, 1, -5, -7, 5, -3, 3, 7, -13, 13, -1]

/-- The columns of the design with 16 runs. -/
def t16 : List (List Int) := [
    t16_0, t16_1, t16_2, t16_3, t16_4, t16_5, t16_6, t16_7, t16_8, t16_9, t16_10, t16_11,
    t16_12, t16_13]

theorem t16_eq : colsOf 14 m16 = t16 := by decide +kernel

theorem alias_16_r0 : aliasRow 16 1360 706 t16 t16_0 = true := by decide +kernel
theorem alias_16_r1 : aliasRow 16 1360 706 t16 t16_1 = true := by decide +kernel
theorem alias_16_r2 : aliasRow 16 1360 706 t16 t16_2 = true := by decide +kernel
theorem alias_16_r3 : aliasRow 16 1360 706 t16 t16_3 = true := by decide +kernel
theorem alias_16_r4 : aliasRow 16 1360 706 t16 t16_4 = true := by decide +kernel
theorem alias_16_r5 : aliasRow 16 1360 706 t16 t16_5 = true := by decide +kernel
theorem alias_16_r6 : aliasRow 16 1360 706 t16 t16_6 = true := by decide +kernel
theorem alias_16_r7 : aliasRow 16 1360 706 t16 t16_7 = true := by decide +kernel
theorem alias_16_r8 : aliasRow 16 1360 706 t16 t16_8 = true := by decide +kernel
theorem alias_16_r9 : aliasRow 16 1360 706 t16 t16_9 = true := by decide +kernel
theorem alias_16_r10 : aliasRow 16 1360 706 t16 t16_10 = true := by decide +kernel
theorem alias_16_r11 : aliasRow 16 1360 706 t16 t16_11 = true := by decide +kernel
theorem alias_16_r12 : aliasRow 16 1360 706 t16 t16_12 = true := by decide +kernel
theorem alias_16_r13 : aliasRow 16 1360 706 t16 t16_13 = true := by decide +kernel

/-- In the design with 16 runs, no column has a correlation above 0.706 in absolute value with a
square or a product of columns. -/
theorem alias_16_le : aliasLe 16 1360 706 t16 = true :=
  allCons (aliasRow 16 1360 706 t16) t16_0 _ alias_16_r0 <|
  allCons (aliasRow 16 1360 706 t16) t16_1 _ alias_16_r1 <|
  allCons (aliasRow 16 1360 706 t16) t16_2 _ alias_16_r2 <|
  allCons (aliasRow 16 1360 706 t16) t16_3 _ alias_16_r3 <|
  allCons (aliasRow 16 1360 706 t16) t16_4 _ alias_16_r4 <|
  allCons (aliasRow 16 1360 706 t16) t16_5 _ alias_16_r5 <|
  allCons (aliasRow 16 1360 706 t16) t16_6 _ alias_16_r6 <|
  allCons (aliasRow 16 1360 706 t16) t16_7 _ alias_16_r7 <|
  allCons (aliasRow 16 1360 706 t16) t16_8 _ alias_16_r8 <|
  allCons (aliasRow 16 1360 706 t16) t16_9 _ alias_16_r9 <|
  allCons (aliasRow 16 1360 706 t16) t16_10 _ alias_16_r10 <|
  allCons (aliasRow 16 1360 706 t16) t16_11 _ alias_16_r11 <|
  allCons (aliasRow 16 1360 706 t16) t16_12 _ alias_16_r12 <|
  allCons (aliasRow 16 1360 706 t16) t16_13 _ alias_16_r13 <|
  rfl

/-- Column 2 and the product of columns 1 and 4 have a correlation of at least 0.705 in absolute value. -/
theorem alias_16_ge : aliasGe 16 1360 705 t16_1 t16_0 t16_3 = true := by decide +kernel

def t28_0 : List Int := [1, -15, -7, -1, 3, 15, 11, -21, -3, -11, -5, 7, 5, -9, -27, 13, -23, -19, -25, 27, 23, -13, 25, -17, 19, 17, 9, 21]
def t28_1 : List Int := [5, 1, -15, -7, -1, 3, 15, 11, -21, -3, -11, -5, 7, 17, -9, -27, 13, -23, -19, -25, 27, 23, -13, 25, -17, 19, 9, 21]
def t28_2 : List Int := [7, 5, 1, -15, -7, -1, 3, 15, 11, -21, -3, -11, -5, 19, 17, -9, -27, 13, -23, -19, -25, 27, 23, -13, 25, -17, 9, 21]
def t28_3 : List Int := [-5, 7, 5, 1, -15, -7, -1, 3, 15, 11, -21, -3, -11, -17, 19, 17, -9, -27, 13, -23, -19, -25, 27, 23, -13, 25, 9, 21]
def t28_4 : List Int := [-11, -5, 7, 5, 1, -15, -7, -1, 3, 15, 11, -21, -3, 25, -17, 19, 17, -9, -27, 13, -23, -19, -25, 27, 23, -13, 9, 21]
def t28_5 : List Int := [-3, -11, -5, 7, 5, 1, -15, -7, -1, 3, 15, 11, -21, -13, 25, -17, 19, 17, -9, -27, 13, -23, -19, -25, 27, 23, 9, 21]
def t28_6 : List Int := [-21, -3, -11, -5, 7, 5, 1, -15, -7, -1, 3, 15, 11, 23, -13, 25, -17, 19, 17, -9, -27, 13, -23, -19, -25, 27, 9, 21]
def t28_7 : List Int := [11, -21, -3, -11, -5, 7, 5, 1, -15, -7, -1, 3, 15, 27, 23, -13, 25, -17, 19, 17, -9, -27, 13, -23, -19, -25, 9, 21]
def t28_8 : List Int := [15, 11, -21, -3, -11, -5, 7, 5, 1, -15, -7, -1, 3, -25, 27, 23, -13, 25, -17, 19, 17, -9, -27, 13, -23, -19, 9, 21]
def t28_9 : List Int := [3, 15, 11, -21, -3, -11, -5, 7, 5, 1, -15, -7, -1, -19, -25, 27, 23, -13, 25, -17, 19, 17, -9, -27, 13, -23, 9, 21]
def t28_10 : List Int := [-1, 3, 15, 11, -21, -3, -11, -5, 7, 5, 1, -15, -7, -23, -19, -25, 27, 23, -13, 25, -17, 19, 17, -9, -27, 13, 9, 21]
def t28_11 : List Int := [-7, -1, 3, 15, 11, -21, -3, -11, -5, 7, 5, 1, -15, 13, -23, -19, -25, 27, 23, -13, 25, -17, 19, 17, -9, -27, 9, 21]
def t28_12 : List Int := [-15, -7, -1, 3, 15, 11, -21, -3, -11, -5, 7, 5, 1, -27, 13, -23, -19, -25, 27, 23, -13, 25, -17, 19, 17, -9, 9, 21]
def t28_13 : List Int := [9, -17, -19, 17, -25, 13, -23, -27, 25, 19, 23, -13, 27, 1, 5, 7, -5, -11, -3, -21, 11, 15, 3, -1, -7, -15, 21, -9]
def t28_14 : List Int := [27, 9, -17, -19, 17, -25, 13, -23, -27, 25, 19, 23, -13, -15, 1, 5, 7, -5, -11, -3, -21, 11, 15, 3, -1, -7, 21, -9]
def t28_15 : List Int := [-13, 27, 9, -17, -19, 17, -25, 13, -23, -27, 25, 19, 23, -7, -15, 1, 5, 7, -5, -11, -3, -21, 11, 15, 3, -1, 21, -9]
def t28_16 : List Int := [23, -13, 27, 9, -17, -19, 17, -25, 13, -23, -27, 25, 19, -1, -7, -15, 1, 5, 7, -5, -11, -3, -21, 11, 15, 3, 21, -9]
def t28_17 : List Int := [19, 23, -13, 27, 9, -17, -19, 17, -25, 13, -23, -27, 25, 3, -1, -7, -15, 1, 5, 7, -5, -11, -3, -21, 11, 15, 21, -9]
def t28_18 : List Int := [25, 19, 23, -13, 27, 9, -17, -19, 17, -25, 13, -23, -27, 15, 3, -1, -7, -15, 1, 5, 7, -5, -11, -3, -21, 11, 21, -9]
def t28_19 : List Int := [-27, 25, 19, 23, -13, 27, 9, -17, -19, 17, -25, 13, -23, 11, 15, 3, -1, -7, -15, 1, 5, 7, -5, -11, -3, -21, 21, -9]
def t28_20 : List Int := [-23, -27, 25, 19, 23, -13, 27, 9, -17, -19, 17, -25, 13, -21, 11, 15, 3, -1, -7, -15, 1, 5, 7, -5, -11, -3, 21, -9]
def t28_21 : List Int := [13, -23, -27, 25, 19, 23, -13, 27, 9, -17, -19, 17, -25, -3, -21, 11, 15, 3, -1, -7, -15, 1, 5, 7, -5, -11, 21, -9]
def t28_22 : List Int := [-25, 13, -23, -27, 25, 19, 23, -13, 27, 9, -17, -19, 17, -11, -3, -21, 11, 15, 3, -1, -7, -15, 1, 5, 7, -5, 21, -9]
def t28_23 : List Int := [17, -25, 13, -23, -27, 25, 19, 23, -13, 27, 9, -17, -19, -5, -11, -3, -21, 11, 15, 3, -1, -7, -15, 1, 5, 7, 21, -9]
def t28_24 : List Int := [-19, 17, -25, 13, -23, -27, 25, 19, 23, -13, 27, 9, -17, 7, -5, -11, -3, -21, 11, 15, 3, -1, -7, -15, 1, 5, 21, -9]
def t28_25 : List Int := [-17, -19, 17, -25, 13, -23, -27, 25, 19, 23, -13, 27, 9, 5, 7, -5, -11, -3, -21, 11, 15, 3, -1, -7, -15, 1, 21, -9]

/-- The columns of the design with 28 runs. -/
def t28 : List (List Int) := [
    t28_0, t28_1, t28_2, t28_3, t28_4, t28_5, t28_6, t28_7, t28_8, t28_9, t28_10, t28_11,
    t28_12, t28_13, t28_14, t28_15, t28_16, t28_17, t28_18, t28_19, t28_20, t28_21, t28_22,
    t28_23, t28_24, t28_25]

theorem t28_eq : colsOf 26 m28 = t28 := by decide +kernel

theorem alias_28_r0 : aliasRow 28 7308 588 t28 t28_0 = true := by decide +kernel
theorem alias_28_r1 : aliasRow 28 7308 588 t28 t28_1 = true := by decide +kernel
theorem alias_28_r2 : aliasRow 28 7308 588 t28 t28_2 = true := by decide +kernel
theorem alias_28_r3 : aliasRow 28 7308 588 t28 t28_3 = true := by decide +kernel
theorem alias_28_r4 : aliasRow 28 7308 588 t28 t28_4 = true := by decide +kernel
theorem alias_28_r5 : aliasRow 28 7308 588 t28 t28_5 = true := by decide +kernel
theorem alias_28_r6 : aliasRow 28 7308 588 t28 t28_6 = true := by decide +kernel
theorem alias_28_r7 : aliasRow 28 7308 588 t28 t28_7 = true := by decide +kernel
theorem alias_28_r8 : aliasRow 28 7308 588 t28 t28_8 = true := by decide +kernel
theorem alias_28_r9 : aliasRow 28 7308 588 t28 t28_9 = true := by decide +kernel
theorem alias_28_r10 : aliasRow 28 7308 588 t28 t28_10 = true := by decide +kernel
theorem alias_28_r11 : aliasRow 28 7308 588 t28 t28_11 = true := by decide +kernel
theorem alias_28_r12 : aliasRow 28 7308 588 t28 t28_12 = true := by decide +kernel
theorem alias_28_r13 : aliasRow 28 7308 588 t28 t28_13 = true := by decide +kernel
theorem alias_28_r14 : aliasRow 28 7308 588 t28 t28_14 = true := by decide +kernel
theorem alias_28_r15 : aliasRow 28 7308 588 t28 t28_15 = true := by decide +kernel
theorem alias_28_r16 : aliasRow 28 7308 588 t28 t28_16 = true := by decide +kernel
theorem alias_28_r17 : aliasRow 28 7308 588 t28 t28_17 = true := by decide +kernel
theorem alias_28_r18 : aliasRow 28 7308 588 t28 t28_18 = true := by decide +kernel
theorem alias_28_r19 : aliasRow 28 7308 588 t28 t28_19 = true := by decide +kernel
theorem alias_28_r20 : aliasRow 28 7308 588 t28 t28_20 = true := by decide +kernel
theorem alias_28_r21 : aliasRow 28 7308 588 t28 t28_21 = true := by decide +kernel
theorem alias_28_r22 : aliasRow 28 7308 588 t28 t28_22 = true := by decide +kernel
theorem alias_28_r23 : aliasRow 28 7308 588 t28 t28_23 = true := by decide +kernel
theorem alias_28_r24 : aliasRow 28 7308 588 t28 t28_24 = true := by decide +kernel
theorem alias_28_r25 : aliasRow 28 7308 588 t28 t28_25 = true := by decide +kernel

/-- In the design with 28 runs, no column has a correlation above 0.588 in absolute value with a
square or a product of columns. -/
theorem alias_28_le : aliasLe 28 7308 588 t28 = true :=
  allCons (aliasRow 28 7308 588 t28) t28_0 _ alias_28_r0 <|
  allCons (aliasRow 28 7308 588 t28) t28_1 _ alias_28_r1 <|
  allCons (aliasRow 28 7308 588 t28) t28_2 _ alias_28_r2 <|
  allCons (aliasRow 28 7308 588 t28) t28_3 _ alias_28_r3 <|
  allCons (aliasRow 28 7308 588 t28) t28_4 _ alias_28_r4 <|
  allCons (aliasRow 28 7308 588 t28) t28_5 _ alias_28_r5 <|
  allCons (aliasRow 28 7308 588 t28) t28_6 _ alias_28_r6 <|
  allCons (aliasRow 28 7308 588 t28) t28_7 _ alias_28_r7 <|
  allCons (aliasRow 28 7308 588 t28) t28_8 _ alias_28_r8 <|
  allCons (aliasRow 28 7308 588 t28) t28_9 _ alias_28_r9 <|
  allCons (aliasRow 28 7308 588 t28) t28_10 _ alias_28_r10 <|
  allCons (aliasRow 28 7308 588 t28) t28_11 _ alias_28_r11 <|
  allCons (aliasRow 28 7308 588 t28) t28_12 _ alias_28_r12 <|
  allCons (aliasRow 28 7308 588 t28) t28_13 _ alias_28_r13 <|
  allCons (aliasRow 28 7308 588 t28) t28_14 _ alias_28_r14 <|
  allCons (aliasRow 28 7308 588 t28) t28_15 _ alias_28_r15 <|
  allCons (aliasRow 28 7308 588 t28) t28_16 _ alias_28_r16 <|
  allCons (aliasRow 28 7308 588 t28) t28_17 _ alias_28_r17 <|
  allCons (aliasRow 28 7308 588 t28) t28_18 _ alias_28_r18 <|
  allCons (aliasRow 28 7308 588 t28) t28_19 _ alias_28_r19 <|
  allCons (aliasRow 28 7308 588 t28) t28_20 _ alias_28_r20 <|
  allCons (aliasRow 28 7308 588 t28) t28_21 _ alias_28_r21 <|
  allCons (aliasRow 28 7308 588 t28) t28_22 _ alias_28_r22 <|
  allCons (aliasRow 28 7308 588 t28) t28_23 _ alias_28_r23 <|
  allCons (aliasRow 28 7308 588 t28) t28_24 _ alias_28_r24 <|
  allCons (aliasRow 28 7308 588 t28) t28_25 _ alias_28_r25 <|
  rfl

/-- Column 24 and the product of columns 14 and 15 have a correlation of at least 0.587 in absolute value. -/
theorem alias_28_ge : aliasGe 28 7308 587 t28_23 t28_13 t28_14 = true := by decide +kernel

#print axioms alias_16_le
#print axioms alias_16_ge
#print axioms t16_eq
#print axioms alias_28_le
#print axioms alias_28_ge
#print axioms t28_eq

end OLH
