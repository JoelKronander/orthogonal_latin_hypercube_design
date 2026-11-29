import OLH_circulant4

/-!
Prints the statements and the axioms of Propositions 2 and 5 of the paper as general theorems.
The files `OLH_prop2_examples.lean`, `OLH_prop2_40.lean` and `OLH_prop5_examples.lean` show
that the designs of the paper are designs of these two propositions (`run_examples.sh`).
-/

open OLH OLHCirc

#check @tcb
#check @prop2
#print axioms prop2
#check @gs
#check @prop5
#print axioms prop5
#print axioms sum_rr
#print axioms sum_ss
#print axioms sum_rs
#print axioms sum_sr
#print axioms conv_comm
#print axioms pac_symm
