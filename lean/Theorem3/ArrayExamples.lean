import Theorem3.Array

/-!
# The designs of Theorem 3 (d): `2^m − 4` columns for `2^m` runs

Written by `programs/rule/gen_array_lean.py`.  For each `m`: the coefficients `c` of the shift register
(`τ^r = Σ c_i τ^i`, `r = m − 2`) and the four rows of the array of Proposition 5, each with the terms
(weight, exponent) of its four blocks; the shift of a block is added to its exponents.  The kernel
evaluates the conditions of `array_isOLH` for them.  The file has no table of rows of a design.
-/

set_option maxRecDepth 1000000

namespace OLHArr

open OLH

/-- 8 runs, 4 columns: the weights 1, 2 and 4.  The field with 2 elements: `τ^1 = 1`. -/
def c3 : List Bool := [true]

def rows3 : List Row :=
  [([(1, 0)], [(2, 0)], [(4, 0)], []),
   ([(-2, 0)], [(1, 0)], [], [(4, 0)]),
   ([(-4, 0)], [], [(1, 0)], [(-2, 0)]),
   ([], [(-4, 0)], [(2, 0)], [(1, 0)])]

/-- Proposition 5 applies: an orthogonal Latin hypercube with 8 runs and 4 columns. -/
theorem olh_8_4 : IsOLH 8 4 (design 3 (arraySpecs (sv c3) 1 rows3)) :=
  array_isOLH 1 1 c3 rows3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- 64 runs, 60 columns: Gaussian-integer pair.  The field with 16 elements: `τ^4 = 1 + τ`. -/
def c6 : List Bool := [true, true, false, false]

def rows6 : List Row :=
  [([(1, 0), (32, 1)], [(-2, 6)], [(8, 10), (-4, 11)], [(-16, 2)]),
   ([(2, 0)], [(1, 6), (32, 7)], [(16, 10)], [(8, 2), (-4, 3)]),
   ([(-8, 0), (4, 14)], [(-16, 6)], [(32, 9), (1, 10)], [(2, 2)]),
   ([(16, 0)], [(4, 5), (-8, 6)], [(-2, 10)], [(32, 1), (1, 2)])]

/-- Proposition 5 applies: an orthogonal Latin hypercube with 64 runs and 60 columns. -/
theorem olh_64_60 : IsOLH 64 60 (design 6 (arraySpecs (sv c6) 15 rows6)) :=
  array_isOLH 4 15 c6 rows6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- 128 runs, 124 columns: (1 - 32z, 2 + 64z^2, 16 + 4z - 8z^2).  The field with 32 elements: `τ^5 = 1 + τ^2`. -/
def c7 : List Bool := [true, false, true, false, false]

def rows7 : List Row :=
  [([(1, 0), (-32, 1)], [(2, 9), (64, 11)], [(16, 20), (4, 21), (-8, 22)], []),
   ([(-2, 0), (-64, 29)], [(-32, 8), (1, 9)], [], [(16, 18), (4, 19), (-8, 20)]),
   ([(-16, 0), (8, 29), (-4, 30)], [], [(-32, 19), (1, 20)], [(-2, 18), (-64, 20)]),
   ([], [(8, 7), (-4, 8), (-16, 9)], [(64, 18), (2, 20)], [(1, 18), (-32, 19)])]

/-- Proposition 5 applies: an orthogonal Latin hypercube with 128 runs and 124 columns. -/
theorem olh_128_124 : IsOLH 128 124 (design 7 (arraySpecs (sv c7) 31 rows7)) :=
  array_isOLH 5 31 c7 rows7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- 1024 runs, 1020 columns: three sequences in w = z^51, w^5 = 1.  The field with 256 elements: `τ^8 = 1 + τ^2 + τ^3 + τ^4`. -/
def c10 : List Bool := [true, false, true, true, true, false, false, false]

def rows10 : List Row :=
  [([(1, 0), (-32, 51), (128, 102), (64, 153)], [(2, 87), (-512, 138)], [(-16, 75), (256, 126), (4, 177), (8, 228)], []),
   ([(-2, 0), (512, 204)], [(-32, 36), (1, 87), (64, 189), (128, 240)], [], [(256, 38), (4, 89), (8, 140), (-16, 242)]),
   ([(-4, 0), (-256, 51), (16, 102), (-8, 204)], [], [(64, 24), (128, 75), (-32, 126), (1, 177)], [(-2, 89), (512, 140)]),
   ([], [(-8, 36), (-4, 87), (-256, 138), (16, 189)], [(-512, 126), (2, 177)], [(1, 89), (-32, 140), (128, 191), (64, 242)])]

/-- Proposition 5 applies: an orthogonal Latin hypercube with 1024 runs and 1020 columns. -/
theorem olh_1024_1020 : IsOLH 1024 1020 (design 10 (arraySpecs (sv c10) 255 rows10)) :=
  array_isOLH 8 255 c10 rows10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- 2048 runs, 2044 columns: (128 - 512z + z^2, -32 - 2z^2 - 256z^3 - 16z^4, -8 - 4z^2 + 1024z^3 + 64z^4).  The field with 512 elements: `τ^9 = 1 + τ^4`. -/
def c11 : List Bool := [true, false, false, false, true, false, false, false, false]

def rows11 : List Row :=
  [([(128, 0), (-512, 1), (1, 2)], [(-32, 225), (-2, 227), (-256, 228), (-16, 229)], [(-8, 360), (-4, 362), (1024, 363), (64, 364)], []),
   ([(32, 0), (16, 507), (256, 508), (2, 509)], [(1, 223), (-512, 224), (128, 225)], [], [(-8, 9), (-4, 11), (1024, 12), (64, 13)]),
   ([(8, 0), (-64, 507), (-1024, 508), (4, 509)], [], [(1, 358), (-512, 359), (128, 360)], [(32, 9), (2, 11), (256, 12), (16, 13)]),
   ([], [(-64, 221), (-1024, 222), (4, 223), (8, 225)], [(-16, 356), (-256, 357), (-2, 358), (-32, 360)], [(128, 9), (-512, 10), (1, 11)])]

/-- Proposition 5 applies: an orthogonal Latin hypercube with 2048 runs and 2044 columns. -/
theorem olh_2048_2044 : IsOLH 2048 2044 (design 11 (arraySpecs (sv c11) 511 rows11)) :=
  array_isOLH 9 511 c11 rows11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- 4096 runs, 4092 columns: Gaussian-integer pair.  The field with 1024 elements: `τ^10 = 1 + τ^3`. -/
def c12 : List Bool := [true, false, false, true, false, false, false, false, false, false]

def rows12 : List Row :=
  [([(1, 0), (32, 1), (512, 2), (-256, 3)], [(-2, 198), (-1024, 200)], [(64, 504), (2048, 505), (-8, 506), (4, 507)], [(-128, 106), (16, 108)]),
   ([(2, 0), (1024, 2)], [(1, 198), (32, 199), (512, 200), (-256, 201)], [(128, 504), (-16, 506)], [(64, 106), (2048, 107), (-8, 108), (4, 109)]),
   ([(-64, 0), (-4, 1020), (8, 1021), (-2048, 1022)], [(16, 196), (-128, 198)], [(-256, 501), (512, 502), (32, 503), (1, 504)], [(1024, 104), (2, 106)]),
   ([(128, 0), (-16, 1021)], [(-4, 195), (8, 196), (-2048, 197), (-64, 198)], [(-1024, 502), (-2, 504)], [(-256, 103), (512, 104), (32, 105), (1, 106)])]

/-- Proposition 5 applies: an orthogonal Latin hypercube with 4096 runs and 4092 columns. -/
theorem olh_4096_4092 : IsOLH 4096 4092 (design 12 (arraySpecs (sv c12) 1023 rows12)) :=
  array_isOLH 10 1023 c12 rows12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OLHArr
