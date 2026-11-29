import FC17
import FC20
import FC21
import FC25
import FC29
import FC32
import FC33
import FC36
import FC37
import FC40
import FC41
import FC44
import FC45
import FC48
import FC49
import FC52
import FC56
import FC57
import FC60
import FC61

/-! Orthogonal Latin hypercubes from four circulant blocks in the Goethals–Seidel array with a border that is
constant on each block.  Each design is checked by kernel evaluation in its own files `FC<n>*.lean`.

Four border rows (plus a row of zeros when `n` is odd): `n - 4` columns for `n = 32, 40, 52, 56`,
`n - 5` columns for `n = 17, 29, 33, 41, 57`.
Eight border rows (plus a row of zeros when `n` is odd): `n - 8` columns for `n = 20, 36, 44, 48, 60`,
`n - 9` columns for `n = 21, 25, 37, 45, 49, 61`. -/

namespace OLH

theorem exists_olh_17_12 : ∃ D : List (List Int), IsOLH 17 12 D := ⟨fc17, olh_17_12⟩
theorem exists_olh_20_12 : ∃ D : List (List Int), IsOLH 20 12 D := ⟨fc20, olh_20_12⟩
theorem exists_olh_21_12 : ∃ D : List (List Int), IsOLH 21 12 D := ⟨fc21, olh_21_12⟩
theorem exists_olh_25_16 : ∃ D : List (List Int), IsOLH 25 16 D := ⟨fc25, olh_25_16⟩
theorem exists_olh_29_24 : ∃ D : List (List Int), IsOLH 29 24 D := ⟨fc29, olh_29_24⟩
theorem exists_olh_32_28 : ∃ D : List (List Int), IsOLH 32 28 D := ⟨fc32, olh_32_28⟩
theorem exists_olh_33_28 : ∃ D : List (List Int), IsOLH 33 28 D := ⟨fc33, olh_33_28⟩
theorem exists_olh_36_28 : ∃ D : List (List Int), IsOLH 36 28 D := ⟨fc36, olh_36_28⟩
theorem exists_olh_37_28 : ∃ D : List (List Int), IsOLH 37 28 D := ⟨fc37, olh_37_28⟩
theorem exists_olh_40_36 : ∃ D : List (List Int), IsOLH 40 36 D := ⟨fc40, olh_40_36⟩
theorem exists_olh_41_36 : ∃ D : List (List Int), IsOLH 41 36 D := ⟨fc41, olh_41_36⟩
theorem exists_olh_44_36 : ∃ D : List (List Int), IsOLH 44 36 D := ⟨fc44, olh_44_36⟩
theorem exists_olh_45_36 : ∃ D : List (List Int), IsOLH 45 36 D := ⟨fc45, olh_45_36⟩
theorem exists_olh_48_40 : ∃ D : List (List Int), IsOLH 48 40 D := ⟨fc48, olh_48_40⟩
theorem exists_olh_49_40 : ∃ D : List (List Int), IsOLH 49 40 D := ⟨fc49, olh_49_40⟩
theorem exists_olh_52_48 : ∃ D : List (List Int), IsOLH 52 48 D := ⟨fc52, olh_52_48⟩
theorem exists_olh_56_52 : ∃ D : List (List Int), IsOLH 56 52 D := ⟨fc56, olh_56_52⟩
theorem exists_olh_57_52 : ∃ D : List (List Int), IsOLH 57 52 D := ⟨fc57, olh_57_52⟩
theorem exists_olh_60_52 : ∃ D : List (List Int), IsOLH 60 52 D := ⟨fc60, olh_60_52⟩
theorem exists_olh_61_52 : ∃ D : List (List Int), IsOLH 61 52 D := ⟨fc61, olh_61_52⟩

/-- `n - 4` columns at 32, 40, 52 and 56 runs. -/
theorem exists_olh_sub_four (n : Nat) (h : n = 32 ∨ n = 40 ∨ n = 52 ∨ n = 56) :
    ∃ D : List (List Int), IsOLH n (n - 4) D := by
  rcases h with h | h | h | h <;> subst h
  · exact exists_olh_32_28
  · exact exists_olh_40_36
  · exact exists_olh_52_48
  · exact exists_olh_56_52

/-- `n - 8` columns at 20, 36, 44, 48 and 60 runs. -/
theorem exists_olh_sub_eight (n : Nat) (h : n = 20 ∨ n = 36 ∨ n = 44 ∨ n = 48 ∨ n = 60) :
    ∃ D : List (List Int), IsOLH n (n - 8) D := by
  rcases h with h | h | h | h | h <;> subst h
  · exact exists_olh_20_12
  · exact exists_olh_36_28
  · exact exists_olh_44_36
  · exact exists_olh_48_40
  · exact exists_olh_60_52

end OLH
