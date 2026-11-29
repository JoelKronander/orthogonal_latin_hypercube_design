import FC31
import FC35
import FC39
import FC43
import FC47
import FC51
import FC53
import FC55
import FC59

/-! Further orthogonal Latin hypercubes from four circulant blocks in the Goethals–Seidel array with a border
that is constant on each block (28 November 2026).

Seven border rows and the level 0 inside the first sequence (no row of zeros): `n - 7` columns for
`n = 31, 35, 39, 43, 47, 51, 55`.
Eight border rows and a row of zeros: `n - 9` columns for `n = 53`.
Eleven border rows and the level 0 inside the first sequence: `n - 11` columns for `n = 59`.
Each design is checked by kernel evaluation in its own files `FC<n>*.lean`. -/

namespace OLH

theorem exists_olh_31_24 : ∃ D : List (List Int), IsOLH 31 24 D := ⟨fc31, olh_31_24⟩
theorem exists_olh_35_28 : ∃ D : List (List Int), IsOLH 35 28 D := ⟨fc35, olh_35_28⟩
theorem exists_olh_39_32 : ∃ D : List (List Int), IsOLH 39 32 D := ⟨fc39, olh_39_32⟩
theorem exists_olh_43_36 : ∃ D : List (List Int), IsOLH 43 36 D := ⟨fc43, olh_43_36⟩
theorem exists_olh_47_40 : ∃ D : List (List Int), IsOLH 47 40 D := ⟨fc47, olh_47_40⟩
theorem exists_olh_51_44 : ∃ D : List (List Int), IsOLH 51 44 D := ⟨fc51, olh_51_44⟩
theorem exists_olh_53_44 : ∃ D : List (List Int), IsOLH 53 44 D := ⟨fc53, olh_53_44⟩
theorem exists_olh_55_48 : ∃ D : List (List Int), IsOLH 55 48 D := ⟨fc55, olh_55_48⟩
theorem exists_olh_59_48 : ∃ D : List (List Int), IsOLH 59 48 D := ⟨fc59, olh_59_48⟩

/-- `n - 7` columns at 31, 35, 39, 43, 47, 51 and 55 runs. -/
theorem exists_olh_sub_seven (n : Nat)
    (h : n = 31 ∨ n = 35 ∨ n = 39 ∨ n = 43 ∨ n = 47 ∨ n = 51 ∨ n = 55) :
    ∃ D : List (List Int), IsOLH n (n - 7) D := by
  rcases h with h | h | h | h | h | h | h <;> subst h
  · exact exists_olh_31_24
  · exact exists_olh_35_28
  · exact exists_olh_39_32
  · exact exists_olh_43_36
  · exact exists_olh_47_40
  · exact exists_olh_51_44
  · exact exists_olh_55_48

end OLH
