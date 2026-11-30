import OLH
import OLH_upper
import OLH_stack
import OLH_many
import OLH_dist
import OLH_alias
import OLH_lattice
import FourSq
import OLH_law_cases
import Border
import OLH_product
import Prod48
import Prod56
import Prod72
import Prod84
import Prod140
import Prod196
import OLH_fc
import OLH_fc2
import R64
import RuleMain
import Rule16
import Rule256
import Rule65536
import RulePrim
import RulePlus
import RulePlusSmall
import Doubling
import DoublingRule
/-!
Everything except the designs with 40 and 256 runs, the 16-run design of Theorem 4 and the growth theorems.
For every theorem: its statement and the axioms it depends on.
Expected axioms: `propext`, `Classical.choice`, `Quot.sound` and no others.
-/
#check @OLH.exists_olh_11_8
#print axioms OLH.exists_olh_11_8
#check @OLH.no_saturated_of_four_dvd
#print axioms OLH.no_saturated_of_four_dvd
#check @OLH.no_saturated_of_three_dvd
#print axioms OLH.no_saturated_of_three_dvd
#check @OLH.stack_pow
#print axioms OLH.stack_pow
#check @OLH.stack_pow_iter
#print axioms OLH.stack_pow_iter
#check @OLH.olh_15_10
#print axioms OLH.olh_15_10
#check @OLH.olh_16_14
#print axioms OLH.olh_16_14
#check @OLH.olh_17_10
#print axioms OLH.olh_17_10
#check @OLH.olh_19_14
#print axioms OLH.olh_19_14
#check @OLH.olh_20_10
#print axioms OLH.olh_20_10
#check @OLH.olh_21_9
#print axioms OLH.olh_21_9
#check @OLH.olh_23_18
#print axioms OLH.olh_23_18
#check @OLH.olh_24_18
#print axioms OLH.olh_24_18
#check @OLH.olh_25_18
#print axioms OLH.olh_25_18
#check @OLH.olh_27_22
#print axioms OLH.olh_27_22
#check @OLH.olh_28_26
#print axioms OLH.olh_28_26
#check @OLH.olh_29_26
#print axioms OLH.olh_29_26
#check @OLH.olh_31_11
#print axioms OLH.olh_31_11
#check @OLH.olh_32_10
#print axioms OLH.olh_32_10
#check @OLH.olh_33_10
#print axioms OLH.olh_33_10
#check @OLH.olh_35_11
#print axioms OLH.olh_35_11
#check @OLH.olh_36_11
#print axioms OLH.olh_36_11
#check @OLH.olh_37_11
#print axioms OLH.olh_37_11
#check @OLH.olh_39_11
#print axioms OLH.olh_39_11
#check @OLH.olh_40_11
#print axioms OLH.olh_40_11
#check @OLH.olh_41_11
#print axioms OLH.olh_41_11
#check @OLH.olh_43_10
#print axioms OLH.olh_43_10
#check @OLH.olh_44_10
#print axioms OLH.olh_44_10
#check @OLH.olh_45_11
#print axioms OLH.olh_45_11
#check @OLH.olh_53_11
#print axioms OLH.olh_53_11
#check @OLH.kstar_16
#print axioms OLH.kstar_16
#check @OLH.kstar_28
#print axioms OLH.kstar_28
#check @OLH.dist_16
#print axioms OLH.dist_16
#check @OLH.dist_28
#print axioms OLH.dist_28
#check @OLH.alias_16_le
#print axioms OLH.alias_16_le
#check @OLH.alias_16_ge
#print axioms OLH.alias_16_ge
#check @OLH.alias_28_le
#print axioms OLH.alias_28_le
#check @OLH.alias_28_ge
#print axioms OLH.alias_28_ge
#check @OLHLattice.lattice_16
#print axioms OLHLattice.lattice_16
#check @OLHLattice.lattice_28
#print axioms OLHLattice.lattice_28
#check @OLHLattice.lattice_40
#print axioms OLHLattice.lattice_40
#check @OLHLattice.lattice_52
#print axioms OLHLattice.lattice_52
#check @OLHLattice.lattice_88
#print axioms OLHLattice.lattice_88
#check @OLH.four_squares
#print axioms OLH.four_squares
#check @OLH.no_olh_8
#print axioms OLH.no_olh_8
#check @OLH.no_olh_12
#print axioms OLH.no_olh_12
#check @OLH.no_olh_20
#print axioms OLH.no_olh_20
#check @OLH.no_olh_24
#print axioms OLH.no_olh_24
#check @OLH.no_olh_32
#print axioms OLH.no_olh_32
#check @OLH.no_olh_36
#print axioms OLH.no_olh_36
#check @OLH.no_olh_44
#print axioms OLH.no_olh_44
#check @OLH.no_olh_48
#print axioms OLH.no_olh_48
#check @OLH.no_olh_56
#print axioms OLH.no_olh_56
#check @OLH.no_olh_60
#print axioms OLH.no_olh_60
#check @OLH.no_olh_64
#print axioms OLH.no_olh_64
#check @OLH.no_olh_68
#print axioms OLH.no_olh_68
#check @OLH.no_olh_72
#print axioms OLH.no_olh_72
#check @OLH.no_olh_76
#print axioms OLH.no_olh_76
#check @OLH.no_olh_80
#print axioms OLH.no_olh_80
#check @OLH.no_olh_84
#print axioms OLH.no_olh_84
#check @OLH.no_olh_92
#print axioms OLH.no_olh_92
#check @OLH.no_olh_96
#print axioms OLH.no_olh_96
#check @OLH.no_olh_100
#print axioms OLH.no_olh_100
#check @OLH.no_olh_104
#print axioms OLH.no_olh_104
#check @OLH.no_olh_108
#print axioms OLH.no_olh_108
#check @OLH.no_olh_116
#print axioms OLH.no_olh_116
#check @OLH.no_olh_120
#print axioms OLH.no_olh_120
#check @OLH.no_olh_128
#print axioms OLH.no_olh_128
#check @OLH.no_olh_132
#print axioms OLH.no_olh_132
#check @OLH.no_olh_140
#print axioms OLH.no_olh_140
#check @OLH.no_olh_144
#print axioms OLH.no_olh_144
#check @OLH.no_olh_152
#print axioms OLH.no_olh_152
#check @OLH.no_olh_156
#print axioms OLH.no_olh_156
#check @OLH.no_olh_160
#print axioms OLH.no_olh_160
#check @OLH.no_olh_164
#print axioms OLH.no_olh_164
#check @OLH.no_olh_168
#print axioms OLH.no_olh_168
#check @OLH.no_olh_172
#print axioms OLH.no_olh_172
#check @OLH.no_olh_176
#print axioms OLH.no_olh_176
#check @OLH.no_olh_180
#print axioms OLH.no_olh_180
#check @OLH.no_olh_188
#print axioms OLH.no_olh_188
#check @OLH.no_olh_192
#print axioms OLH.no_olh_192
#check @OLH.no_olh_200
#print axioms OLH.no_olh_200
#check @OLH.no_olh_204
#print axioms OLH.no_olh_204
#check @OLH.no_olh_208
#print axioms OLH.no_olh_208
#check @OLH.no_olh_212
#print axioms OLH.no_olh_212
#check @OLH.no_olh_216
#print axioms OLH.no_olh_216
#check @OLH.no_olh_224
#print axioms OLH.no_olh_224
#check @OLH.no_olh_228
#print axioms OLH.no_olh_228
#check @OLH.no_olh_232
#print axioms OLH.no_olh_232
#check @OLH.no_olh_236
#print axioms OLH.no_olh_236
#check @OLH.no_olh_240
#print axioms OLH.no_olh_240
#check @OLH.no_olh_248
#print axioms OLH.no_olh_248
#check @OLH.no_olh_252
#print axioms OLH.no_olh_252
#check @OLH.no_olh_260
#print axioms OLH.no_olh_260
#check @OLH.no_olh_264
#print axioms OLH.no_olh_264
#check @OLH.no_olh_272
#print axioms OLH.no_olh_272
#check @OLH.no_olh_276
#print axioms OLH.no_olh_276
#check @OLH.no_olh_280
#print axioms OLH.no_olh_280
#check @OLH.no_olh_284
#print axioms OLH.no_olh_284
#check @OLH.no_olh_288
#print axioms OLH.no_olh_288
#check @OLH.no_olh_296
#print axioms OLH.no_olh_296
#check @OLH.no_olh_300
#print axioms OLH.no_olh_300
#check @OLH.no_olh_308
#print axioms OLH.no_olh_308
#check @OLH.no_olh_312
#print axioms OLH.no_olh_312
#check @OLH.no_olh_316
#print axioms OLH.no_olh_316
#check @OLH.no_olh_320
#print axioms OLH.no_olh_320
#check @OLH.no_olh_324
#print axioms OLH.no_olh_324
#check @OLH.no_olh_328
#print axioms OLH.no_olh_328
#check @OLH.no_olh_332
#print axioms OLH.no_olh_332
#check @OLH.no_olh_336
#print axioms OLH.no_olh_336
#check @OLH.no_olh_340
#print axioms OLH.no_olh_340
#check @OLH.no_olh_344
#print axioms OLH.no_olh_344
#check @OLH.no_olh_348
#print axioms OLH.no_olh_348
#check @OLH.no_olh_356
#print axioms OLH.no_olh_356
#check @OLH.no_olh_360
#print axioms OLH.no_olh_360
#check @OLH.no_olh_368
#print axioms OLH.no_olh_368
#check @OLH.no_olh_372
#print axioms OLH.no_olh_372
#check @OLH.no_olh_380
#print axioms OLH.no_olh_380
#check @OLH.no_olh_384
#print axioms OLH.no_olh_384
#check @OLH.no_olh_388
#print axioms OLH.no_olh_388
#check @OLH.no_olh_392
#print axioms OLH.no_olh_392
#check @OLH.no_olh_396
#print axioms OLH.no_olh_396
#check @OLH.no_olh_400
#print axioms OLH.no_olh_400
#check @OLH.two_squares_of_four_dvd
#print axioms OLH.two_squares_of_four_dvd
#check @OLH.no_olh_of_prime
#print axioms OLH.no_olh_of_prime
#check @OLH.no_olh_of_twelve_dvd
#print axioms OLH.no_olh_of_twelve_dvd
#check @OLH.border_shape
#print axioms OLH.border_shape
#check @OLH.law_of_border
#print axioms OLH.law_of_border
#check @OLH.prod_isOLH
#print axioms OLH.prod_isOLH
#check @OLH.olh_48_18
#print axioms OLH.olh_48_18
#check @OLH.olh_56_26
#print axioms OLH.olh_56_26
#check @OLH.olh_72_18
#print axioms OLH.olh_72_18
#check @OLH.olh_84_26
#print axioms OLH.olh_84_26
#check @OLH.olh_140_26
#print axioms OLH.olh_140_26
#check @OLH.olh_196_16
#print axioms OLH.olh_196_16
#check @OLH.exists_olh_17_12
#print axioms OLH.exists_olh_17_12
#check @OLH.exists_olh_20_12
#print axioms OLH.exists_olh_20_12
#check @OLH.exists_olh_21_12
#print axioms OLH.exists_olh_21_12
#check @OLH.exists_olh_25_16
#print axioms OLH.exists_olh_25_16
#check @OLH.exists_olh_29_24
#print axioms OLH.exists_olh_29_24
#check @OLH.exists_olh_32_28
#print axioms OLH.exists_olh_32_28
#check @OLH.exists_olh_33_28
#print axioms OLH.exists_olh_33_28
#check @OLH.exists_olh_36_28
#print axioms OLH.exists_olh_36_28
#check @OLH.exists_olh_37_28
#print axioms OLH.exists_olh_37_28
#check @OLH.exists_olh_40_36
#print axioms OLH.exists_olh_40_36
#check @OLH.exists_olh_41_36
#print axioms OLH.exists_olh_41_36
#check @OLH.exists_olh_44_36
#print axioms OLH.exists_olh_44_36
#check @OLH.exists_olh_45_36
#print axioms OLH.exists_olh_45_36
#check @OLH.exists_olh_48_40
#print axioms OLH.exists_olh_48_40
#check @OLH.exists_olh_49_40
#print axioms OLH.exists_olh_49_40
#check @OLH.exists_olh_52_48
#print axioms OLH.exists_olh_52_48
#check @OLH.exists_olh_56_52
#print axioms OLH.exists_olh_56_52
#check @OLH.exists_olh_57_52
#print axioms OLH.exists_olh_57_52
#check @OLH.exists_olh_60_52
#print axioms OLH.exists_olh_60_52
#check @OLH.exists_olh_61_52
#print axioms OLH.exists_olh_61_52
#check @OLH.exists_olh_sub_four
#print axioms OLH.exists_olh_sub_four
#check @OLH.exists_olh_sub_eight
#print axioms OLH.exists_olh_sub_eight
#check @OLH.exists_olh_31_24
#print axioms OLH.exists_olh_31_24
#check @OLH.exists_olh_35_28
#print axioms OLH.exists_olh_35_28
#check @OLH.exists_olh_39_32
#print axioms OLH.exists_olh_39_32
#check @OLH.exists_olh_43_36
#print axioms OLH.exists_olh_43_36
#check @OLH.exists_olh_47_40
#print axioms OLH.exists_olh_47_40
#check @OLH.exists_olh_51_44
#print axioms OLH.exists_olh_51_44
#check @OLH.exists_olh_53_44
#print axioms OLH.exists_olh_53_44
#check @OLH.exists_olh_55_48
#print axioms OLH.exists_olh_55_48
#check @OLH.exists_olh_59_48
#print axioms OLH.exists_olh_59_48
#check @OLH.exists_olh_sub_seven
#print axioms OLH.exists_olh_sub_seven
#check @OLH.olh_64_60
#print axioms OLH.olh_64_60
#check @OLH.ruleDesign_isOLH
#print axioms OLH.ruleDesign_isOLH
#check @OLH.rule_general
#print axioms OLH.rule_general
#check @OLH.exists_olh_rule_16
#print axioms OLH.exists_olh_rule_16
#check @OLH.kstar_rule_16
#print axioms OLH.kstar_rule_16
#check @OLH.exists_olh_rule_256
#print axioms OLH.exists_olh_rule_256
#check @OLH.kstar_rule_256
#print axioms OLH.kstar_rule_256
#check @OLH.exists_olh_rule_65536
#print axioms OLH.exists_olh_rule_65536
#check @OLH.kstar_65536
#print axioms OLH.kstar_65536
#check @OLH.adj_step
#print axioms OLH.adj_step
#check @OLH.adj_plus
#print axioms OLH.adj_plus
#check @OLH.rule_adj
#print axioms OLH.rule_adj
#check @OLH.rule_plus
#print axioms OLH.rule_plus
#check @OLH.adjF_step
#print axioms OLH.adjF_step
#check @OLH.doubling
#print axioms OLH.doubling
#check @OLH.half_columns_doubling
#print axioms OLH.half_columns_doubling
#check @OLH.adjF_of_adj
#print axioms OLH.adjF_of_adj
#check @OLH.rule_adj_prim
#print axioms OLH.rule_adj_prim
#check @OLH.rule_doubling
#print axioms OLH.rule_doubling
#check @OLH.half_columns
#print axioms OLH.half_columns
#check @OLH.exists_olh_rule_32_28
#print axioms OLH.exists_olh_rule_32_28
#check @OLH.exists_olh_rule_64_56
#print axioms OLH.exists_olh_rule_64_56
#check @OLH.exists_olh_rule_128_112
#print axioms OLH.exists_olh_rule_128_112
#check @OLH.exists_olh_rule_512_508
#print axioms OLH.exists_olh_rule_512_508
#check @OLH.exists_olh_rule_1024_1016
#print axioms OLH.exists_olh_rule_1024_1016
#check @OLH.exists_olh_rule_131072
#print axioms OLH.exists_olh_rule_131072
#check @OLH.primData_of_field
#print axioms OLH.primData_of_field
#check @OLH.rule_of_field
#print axioms OLH.rule_of_field
#check @OLH.kstar_of_field
#print axioms OLH.kstar_of_field
