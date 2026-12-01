import Mathlib.Tactic.IntervalCases
import Theorem1.MultiplesOfFour

/-!
# The multiples of 4 up to 400 (a remark on Theorem 1)

Of the 100 multiples of 4 up to 400, Theorem 1 (a) excludes `n − 2` columns for 79; the 21 that it does
not exclude begin with 4, 16, 28, 40, 52 and 88.

* `allowed400_sum_of_two_squares`: for the 21 run sizes of `allowed400`, `3(n² − 1)` is a sum of two
  squares.
* `no_olh_upto_400`: for every other multiple of 4 from 4 to 400 there is no orthogonal Latin
  hypercube with `n − 2` columns.  For `n ≡ 0` or `8 (mod 12)` this is Theorem 1 (a); for the 13 other
  run sizes a prime `q ≡ 3 (mod 4)` divides `3(n² − 1)` to an odd power.
-/

namespace OLH

open OLHForms

/-- The 21 run sizes `n`, each with `a` and `b` such that `3(n² − 1) = a² + b²`. -/
def witnesses400 : List (ℕ × ℕ × ℕ) :=
  [(4, 3, 6), (16, 6, 27), (28, 18, 45), (40, 6, 69), (52, 3, 90), (88, 27, 150), (112, 102, 165), (124, 45, 210), (136, 27, 234), (148, 147, 210), (184, 21, 318), (196, 18, 339), (220, 6, 381), (244, 189, 378), (256, 69, 438), (268, 45, 462), (292, 150, 483), (304, 69, 522), (352, 90, 603), (364, 66, 627), (376, 18, 651)]

/-- The multiples of 4 up to 400 for which `3(n² − 1)` is a sum of two squares. -/
def allowed400 : List ℕ := witnesses400.map (·.1)

theorem allowed400_eq : allowed400 = [4, 16, 28, 40, 52, 88, 112, 124, 136, 148, 184, 196, 220, 244, 256, 268, 292, 304, 352, 364, 376] := by decide

theorem allowed400_length : allowed400.length = 21 := by decide

theorem allowed400_sum_of_two_squares :
    ∀ n ∈ allowed400, ∃ a b : ℕ, 3 * (n * n - 1) = a ^ 2 + b ^ 2 := by
  intro n hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
  have h : ∀ x ∈ witnesses400, 3 * (x.1 * x.1 - 1) = x.2.1 ^ 2 + x.2.2 ^ 2 := by decide
  exact ⟨x.2.1, x.2.2, h x hx⟩

/-- Every multiple of 4 from 4 to 400 outside `allowed400` (there are 79) has no orthogonal Latin
hypercube with `n − 2` columns. -/
theorem no_olh_upto_400 (n : ℕ) (h4 : n % 4 = 0) (hn : 4 ≤ n) (h400 : n ≤ 400)
    (hno : n ∉ allowed400) : ¬ HasOLH n (n - 2) := by
  have h12 : n % 12 = 0 ∨ n % 12 = 8 ∨ n % 12 = 4 := by omega
  rcases h12 with h | h | h
  · rintro ⟨D, hD⟩
    exact no_olh_zero_or_eight_mod_twelve hn (Or.inl h) D hD
  · rintro ⟨D, hD⟩
    exact no_olh_zero_or_eight_mod_twelve hn (Or.inr h) D hD
  · obtain ⟨m, rfl⟩ : ∃ m, n = 12 * m + 4 := ⟨n / 12, by omega⟩
    have hm : m ≤ 33 := by omega
    interval_cases m
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 64) (q := 3) (e := 1) (w := 455) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 76) (q := 7) (e := 0) (w := 2475) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · exact absurd (by decide) hno
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 100) (q := 3) (e := 1) (w := 1111) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 160) (q := 7) (e := 0) (w := 10971) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 172) (q := 3) (e := 1) (w := 3287) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 208) (q := 3) (e := 1) (w := 4807) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · exact absurd (by decide) hno
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 232) (q := 7) (e := 0) (w := 23067) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 280) (q := 3) (e := 1) (w := 8711) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 316) (q := 3) (e := 1) (w := 11095) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 328) (q := 7) (e := 0) (w := 46107) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 340) (q := 11) (e := 0) (w := 31527) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · exact absurd (by decide) hno
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 388) (q := 3) (e := 1) (w := 16727) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD
    · rintro ⟨D, hD⟩
      exact no_olh_of_prime_odd_power (n := 400) (q := 7) (e := 0) (w := 68571) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) D hD

end OLH
