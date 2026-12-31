import OMAReductions.R_opg_p_vs_np_R3

open Computability Turing OMA.S_opg_p_vs_np OMA.R_opg_p_vs_np_R3

#check @OMA.R_opg_p_vs_np_R3.H1
#print OMA.R_opg_p_vs_np_R3.H1
#print axioms OMA.R_opg_p_vs_np_R3.main
#print Turing.TM2ComputableInTime
#print Turing.TM2ComputableInPolyTime
#print Turing.FinTM2
#print StateTransition.EvalsToInTime
#print StateTransition.EvalsTo
#print Computability.encodeBool
example : encodeBool true = [true] := rfl
example : encodeBitPair ([true, false], [true]) = [true, true, true, false, false, true] := rfl
