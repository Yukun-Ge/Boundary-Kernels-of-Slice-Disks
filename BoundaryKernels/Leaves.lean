import BoundaryKernels.Tree

/-! Explicit tree from checks/a5_word.json. No external data are loaded by Lean. -/
namespace BK.Square.Tree
open Triangle
set_option maxHeartbeats 3800000
set_option maxRecDepth 10000

def w0_0 := leaf [false,false,true,false]
theorem cw0_0 : Cert w0_0 1 g02 [g01] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_1 := leaf [false,true]
theorem cw0_1 : Cert w0_1 1 g01 [g02] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_2 := leaf [false,true,true,true,false,false,false]
theorem cw0_2 : Cert w0_2 1 g03 [g03] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_3 := leaf [false,false,true,true,true]
theorem cw0_3 : Cert w0_3 1 g06 [g04] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_4 := leaf [false,true,true,true,true,false]
theorem cw0_4 : Cert w0_4 1 g09 [g05] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_5 := leaf [true,true,false,false,false]
theorem cw0_5 : Cert w0_5 1 g04 [g06] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_6 := leaf [true,true,true,false]
theorem cw0_6 : Cert w0_6 1 g10 [g07] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_7 := leaf [true,true,false,false,false,false,true]
theorem cw0_7 : Cert w0_7 1 g08 [g08] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_8 := leaf [true,false,false,false,true]
theorem cw0_8 : Cert w0_8 1 g05 [g09] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_9 := leaf [false,false,false,false,true,true]
theorem cw0_9 : Cert w0_9 1 g07 [g10] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_10 := leaf [true,false,false]
theorem cw0_10 : Cert w0_10 1 g11 [g11] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_11 := leaf [false,false,true,true,true,false,false]
theorem cw0_11 : Cert w0_11 1 g12 [g12] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_12 := leaf [true,false,false,false,true,true,true]
theorem cw0_12 : Cert w0_12 1 g13 [g13] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_13 := leaf [false,false,false,true,true,true,false]
theorem cw0_13 : Cert w0_13 1 g14 [g14] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_14 := leaf [true,false]
theorem cw0_14 : Cert w0_14 1 g24 [g15] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_15 := leaf [false,false,false,false,true]
theorem cw0_15 : Cert w0_15 1 g48 [g16] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_16 := leaf [false,false,false]
theorem cw0_16 : Cert w0_16 1 g36 [g17] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_17 := leaf [false,true,true,true,true]
theorem cw0_17 : Cert w0_17 1 g26 [g18] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_18 := leaf [true,true,true,true,false,false]
theorem cw0_18 : Cert w0_18 1 g37 [g19] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_19 := leaf [false,false,true,true]
theorem cw0_19 : Cert w0_19 1 g50 [g20] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_20 := leaf [true,true,true]
theorem cw0_20 : Cert w0_20 1 g25 [g21] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_21 := leaf [true,true,false,false,false,false]
theorem cw0_21 : Cert w0_21 1 g49 [g22] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_22 := leaf [false,true,false,false,false]
theorem cw0_22 : Cert w0_22 1 g38 [g23] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_23 := leaf [false,true,false,false]
theorem cw0_23 : Cert w0_23 1 g15 [g24] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_24 := leaf [true,true]
theorem cw0_24 : Cert w0_24 1 g21 [g25] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_25 := leaf [true,false,false,false,false]
theorem cw0_25 : Cert w0_25 1 g18 [g26] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_26 := leaf [true,true,true,false,false,false,true]
theorem cw0_26 : Cert w0_26 1 g27 [g27] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_27 := leaf [false,true,true,true,false]
theorem cw0_27 : Cert w0_27 1 g39 [g28] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_28 := leaf [true,true,true,false,false]
theorem cw0_28 : Cert w0_28 1 g51 [g29] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_29 := leaf [false,false,true,true,true,true,false]
theorem cw0_29 : Cert w0_29 1 g30 [g30] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_30 := leaf [false,false,false,true,true,true]
theorem cw0_30 : Cert w0_30 1 g54 [g31] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_31 := leaf [true,false,false,false,true,true]
theorem cw0_31 : Cert w0_31 1 g45 [g32] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_32 := leaf [false,false,true]
theorem cw0_32 : Cert w0_32 1 g33 [g33] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_33 := leaf [false,false,false,true,false]
theorem cw0_33 : Cert w0_33 1 g42 [g34] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_34 := leaf [false]
theorem cw0_34 : Cert w0_34 1 g57 [g35] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_35 := leaf [false,false]
theorem cw0_35 : Cert w0_35 1 g17 [g36] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_36 := leaf [false,false,false,true]
theorem cw0_36 : Cert w0_36 1 g19 [g37] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_37 := leaf [false,false,false,false,true,false]
theorem cw0_37 : Cert w0_37 1 g23 [g38] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_38 := leaf [true,false,false,false,false,true]
theorem cw0_38 : Cert w0_38 1 g28 [g39] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_39 := leaf [true,false,false,false]
theorem cw0_39 : Cert w0_39 1 g52 [g40] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_40 := leaf [true,true,false]
theorem cw0_40 : Cert w0_40 1 g41 [g41] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_41 := leaf [false,true,false,false,false,false]
theorem cw0_41 : Cert w0_41 1 g34 [g42] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_42 := leaf [false,true,true]
theorem cw0_42 : Cert w0_42 1 g43 [g43] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_43 := leaf [true,true,true,true]
theorem cw0_43 : Cert w0_43 1 g58 [g44] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_44 := leaf [false,true,true,true,false,false]
theorem cw0_44 : Cert w0_44 1 g32 [g45] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_45 := leaf [false,false,true,true,true,false]
theorem cw0_45 : Cert w0_45 1 g56 [g46] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_46 := leaf [false,true,true,true,false,false,false,true]
theorem cw0_46 : Cert w0_46 1 g47 [g47] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_47 := leaf [true,true,true,true,false]
theorem cw0_47 : Cert w0_47 1 g16 [g48] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_48 := leaf [false,true,true,true]
theorem cw0_48 : Cert w0_48 1 g22 [g49] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_49 := leaf [true,true,true,false,false,false]
theorem cw0_49 : Cert w0_49 1 g20 [g50] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_50 := leaf [false,false,false,true,true]
theorem cw0_50 : Cert w0_50 1 g29 [g51] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_51 := leaf [false,false,true,true,true,true]
theorem cw0_51 : Cert w0_51 1 g40 [g52] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_52 := leaf [false,true,true,true,true,false,false]
theorem cw0_52 : Cert w0_52 1 g53 [g53] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_53 := leaf [true,true,false,false]
theorem cw0_53 : Cert w0_53 1 g31 [g54] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_54 := leaf [true,false,false,false,false,true,true]
theorem cw0_54 : Cert w0_54 1 g55 [g55] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_55 := leaf [true,true,false,false,false,true]
theorem cw0_55 : Cert w0_55 1 g46 [g56] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_56 := leaf [false,false,false,false]
theorem cw0_56 : Cert w0_56 1 g35 [g57] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_57 := leaf [true]
theorem cw0_57 : Cert w0_57 1 g44 [g58] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_58 := leaf [false,true,false]
theorem cw0_58 : Cert w0_58 1 g59 [g59] :=
  single _ _ _ (by decide +kernel) (by decide +kernel)
def w0_59 := lit [false,true,false,false,false]
theorem cw0_59 : Cert w0_59 1 g23 [] := extra _ _ (by decide +kernel)
def w0_60 := lit [false,true,false,false,false]
theorem cw0_60 : Cert w0_60 1 g23 [] := extra _ _ (by decide +kernel)
def w0_61 := lit [false,true,false,false,false]
theorem cw0_61 : Cert w0_61 1 g23 [] := extra _ _ (by decide +kernel)
def w0_62 := lit [false,true,false,false,false]
theorem cw0_62 : Cert w0_62 1 g23 [] := extra _ _ (by decide +kernel)
def w0_63 := lit [false,true,false,false,false]
theorem cw0_63 : Cert w0_63 1 g23 [] := extra _ _ (by decide +kernel)
def w1_0 := fork [false,true,true,true,false,false,false] w0_0 w0_1
theorem cw1_0 : Cert w1_0 2 g03 [g01,g02] :=
  pair_cert [false,true,true,true,false,false,false] cw0_0 cw0_1 g10 g03 (by decide +kernel) (by decide +kernel)
def w1_1 := fork [] w0_2 w0_3
theorem cw1_1 : Cert w1_1 2 g11 [g03,g04] :=
  pair_cert [] cw0_2 cw0_3 g06 g11 (by decide +kernel) (by decide +kernel)
def w1_2 := fork [] w0_4 w0_5
theorem cw1_2 : Cert w1_2 2 g11 [g05,g06] :=
  pair_cert [] cw0_4 cw0_5 g04 g11 (by decide +kernel) (by decide +kernel)
def w1_3 := fork [] w0_6 w0_7
theorem cw1_3 : Cert w1_3 2 g03 [g07,g08] :=
  pair_cert [] cw0_6 cw0_7 g08 g03 (by decide +kernel) (by decide +kernel)
def w1_4 := fork [] w0_8 w0_9
theorem cw1_4 : Cert w1_4 2 g11 [g09,g10] :=
  pair_cert [] cw0_8 cw0_9 g07 g11 (by decide +kernel) (by decide +kernel)
def w1_5 := fork [] w0_10 w0_11
theorem cw1_5 : Cert w1_5 2 g34 [g11,g12] :=
  pair_cert [] cw0_10 cw0_11 g12 g34 (by decide +kernel) (by decide +kernel)
def w1_6 := fork [] w0_12 w0_13
theorem cw1_6 : Cert w1_6 2 g01 [g13,g14] :=
  pair_cert [] cw0_12 cw0_13 g14 g01 (by decide +kernel) (by decide +kernel)
def w1_7 := fork [] w0_14 w0_15
theorem cw1_7 : Cert w1_7 2 g09 [g15,g16] :=
  pair_cert [] cw0_14 cw0_15 g48 g09 (by decide +kernel) (by decide +kernel)
def w1_8 := fork [] w0_16 w0_17
theorem cw1_8 : Cert w1_8 2 g28 [g17,g18] :=
  pair_cert [] cw0_16 cw0_17 g26 g28 (by decide +kernel) (by decide +kernel)
def w1_9 := fork [] w0_18 w0_19
theorem cw1_9 : Cert w1_9 2 g10 [g19,g20] :=
  pair_cert [] cw0_18 cw0_19 g50 g10 (by decide +kernel) (by decide +kernel)
def w1_10 := fork [] w0_20 w0_21
theorem cw1_10 : Cert w1_10 2 g09 [g21,g22] :=
  pair_cert [] cw0_20 cw0_21 g49 g09 (by decide +kernel) (by decide +kernel)
def w1_11 := fork [] w0_22 w0_23
theorem cw1_11 : Cert w1_11 2 g34 [g23,g24] :=
  pair_cert [] cw0_22 cw0_23 g15 g34 (by decide +kernel) (by decide +kernel)
def w1_12 := fork [] w0_24 w0_25
theorem cw1_12 : Cert w1_12 2 g40 [g25,g26] :=
  pair_cert [] cw0_24 cw0_25 g18 g40 (by decide +kernel) (by decide +kernel)
def w1_13 := fork [] w0_26 w0_27
theorem cw1_13 : Cert w1_13 2 g53 [g27,g28] :=
  pair_cert [] cw0_26 cw0_27 g39 g53 (by decide +kernel) (by decide +kernel)
def w1_14 := fork [] w0_28 w0_29
theorem cw1_14 : Cert w1_14 2 g29 [g29,g30] :=
  pair_cert [] cw0_28 cw0_29 g30 g29 (by decide +kernel) (by decide +kernel)
def w1_15 := fork [] w0_30 w0_31
theorem cw1_15 : Cert w1_15 2 g36 [g31,g32] :=
  pair_cert [] cw0_30 cw0_31 g45 g36 (by decide +kernel) (by decide +kernel)
def w1_16 := fork [] w0_32 w0_33
theorem cw1_16 : Cert w1_16 2 g38 [g33,g34] :=
  pair_cert [] cw0_32 cw0_33 g42 g38 (by decide +kernel) (by decide +kernel)
def w1_17 := fork [false,false,true,false] w0_34 w0_35
theorem cw1_17 : Cert w1_17 2 g40 [g35,g36] :=
  pair_cert [false,false,true,false] cw0_34 cw0_35 g20 g40 (by decide +kernel) (by decide +kernel)
def w1_18 := fork [] w0_36 w0_37
theorem cw1_18 : Cert w1_18 2 g52 [g37,g38] :=
  pair_cert [] cw0_36 cw0_37 g23 g52 (by decide +kernel) (by decide +kernel)
def w1_19 := fork [] w0_38 w0_39
theorem cw1_19 : Cert w1_19 2 g41 [g39,g40] :=
  pair_cert [] cw0_38 cw0_39 g52 g41 (by decide +kernel) (by decide +kernel)
def w1_20 := fork [] w0_40 w0_41
theorem cw1_20 : Cert w1_20 2 g50 [g41,g42] :=
  pair_cert [] cw0_40 cw0_41 g34 g50 (by decide +kernel) (by decide +kernel)
def w1_21 := fork [] w0_42 w0_43
theorem cw1_21 : Cert w1_21 2 g48 [g43,g44] :=
  pair_cert [] cw0_42 cw0_43 g58 g48 (by decide +kernel) (by decide +kernel)
def w1_22 := fork [] w0_44 w0_45
theorem cw1_22 : Cert w1_22 2 g50 [g45,g46] :=
  pair_cert [] cw0_44 cw0_45 g56 g50 (by decide +kernel) (by decide +kernel)
def w1_23 := fork [] w0_46 w0_47
theorem cw1_23 : Cert w1_23 2 g28 [g47,g48] :=
  pair_cert [] cw0_46 cw0_47 g16 g28 (by decide +kernel) (by decide +kernel)
def w1_24 := fork [] w0_48 w0_49
theorem cw1_24 : Cert w1_24 2 g40 [g49,g50] :=
  pair_cert [] cw0_48 cw0_49 g20 g40 (by decide +kernel) (by decide +kernel)
def w1_25 := fork [] w0_50 w0_51
theorem cw1_25 : Cert w1_25 2 g53 [g51,g52] :=
  pair_cert [] cw0_50 cw0_51 g40 g53 (by decide +kernel) (by decide +kernel)
def w1_26 := fork [] w0_52 w0_53
theorem cw1_26 : Cert w1_26 2 g38 [g53,g54] :=
  pair_cert [] cw0_52 cw0_53 g31 g38 (by decide +kernel) (by decide +kernel)
def w1_27 := fork [] w0_54 w0_55
theorem cw1_27 : Cert w1_27 2 g36 [g55,g56] :=
  pair_cert [] cw0_54 cw0_55 g46 g36 (by decide +kernel) (by decide +kernel)
def w1_28 := fork [] w0_56 w0_57
theorem cw1_28 : Cert w1_28 2 g38 [g57,g58] :=
  pair_cert [] cw0_56 cw0_57 g44 g38 (by decide +kernel) (by decide +kernel)
def w1_29 := fork [] w0_58 w0_59
theorem cw1_29 : Cert w1_29 2 g04 [g59] :=
  pair_cert [] cw0_58 cw0_59 g23 g04 (by decide +kernel) (by decide +kernel)
def w1_30 := fork [false,false,true,false] w0_60 w0_61
theorem cw1_30 : Cert w1_30 2 g44 [] :=
  pair_cert [false,false,true,false] cw0_60 cw0_61 g16 g44 (by decide +kernel) (by decide +kernel)
def w1_31 := fork [false,false,true,false] w0_62 w0_63
theorem cw1_31 : Cert w1_31 2 g44 [] :=
  pair_cert [false,false,true,false] cw0_62 cw0_63 g16 g44 (by decide +kernel) (by decide +kernel)
def w2_0 := fork [false,false,true,true,true,false,false] w1_0 w1_1
theorem cw2_0 : Cert w2_0 3 g18 [g01,g02,g03,g04] :=
  pair_cert [false,false,true,true,true,false,false] cw1_0 cw1_1 g41 g18 (by decide +kernel) (by decide +kernel)
def w2_1 := fork [false,false,true,true,true,false,false] w1_2 w1_3
theorem cw2_1 : Cert w2_1 3 g16 [g05,g06,g07,g08] :=
  pair_cert [false,false,true,true,true,false,false] cw1_2 cw1_3 g27 g16 (by decide +kernel) (by decide +kernel)
def w2_2 := fork [] w1_4 w1_5
theorem cw2_2 : Cert w2_2 3 g50 [g09,g10,g11,g12] :=
  pair_cert [] cw1_4 cw1_5 g34 g50 (by decide +kernel) (by decide +kernel)
def w2_3 := fork [] w1_6 w1_7
theorem cw2_3 : Cert w2_3 3 g08 [g13,g14,g15,g16] :=
  pair_cert [] cw1_6 cw1_7 g09 g08 (by decide +kernel) (by decide +kernel)
def w2_4 := fork [] w1_8 w1_9
theorem cw2_4 : Cert w2_4 3 g19 [g17,g18,g19,g20] :=
  pair_cert [] cw1_8 cw1_9 g10 g19 (by decide +kernel) (by decide +kernel)
def w2_5 := fork [] w1_10 w1_11
theorem cw2_5 : Cert w2_5 3 g06 [g21,g22,g23,g24] :=
  pair_cert [] cw1_10 cw1_11 g34 g06 (by decide +kernel) (by decide +kernel)
def w2_6 := fork [] w1_12 w1_13
theorem cw2_6 : Cert w2_6 3 g27 [g25,g26,g27,g28] :=
  pair_cert [] cw1_12 cw1_13 g53 g27 (by decide +kernel) (by decide +kernel)
def w2_7 := fork [] w1_14 w1_15
theorem cw2_7 : Cert w2_7 3 g31 [g29,g30,g31,g32] :=
  pair_cert [] cw1_14 cw1_15 g36 g31 (by decide +kernel) (by decide +kernel)
def w2_8 := fork [] w1_16 w1_17
theorem cw2_8 : Cert w2_8 3 g58 [g33,g34,g35,g36] :=
  pair_cert [] cw1_16 cw1_17 g40 g58 (by decide +kernel) (by decide +kernel)
def w2_9 := fork [] w1_18 w1_19
theorem cw2_9 : Cert w2_9 3 g27 [g37,g38,g39,g40] :=
  pair_cert [] cw1_18 cw1_19 g41 g27 (by decide +kernel) (by decide +kernel)
def w2_10 := fork [] w1_20 w1_21
theorem cw2_10 : Cert w2_10 3 g39 [g41,g42,g43,g44] :=
  pair_cert [] cw1_20 cw1_21 g48 g39 (by decide +kernel) (by decide +kernel)
def w2_11 := fork [] w1_22 w1_23
theorem cw2_11 : Cert w2_11 3 g21 [g45,g46,g47,g48] :=
  pair_cert [] cw1_22 cw1_23 g28 g21 (by decide +kernel) (by decide +kernel)
def w2_12 := fork [] w1_24 w1_25
theorem cw2_12 : Cert w2_12 3 g27 [g49,g50,g51,g52] :=
  pair_cert [] cw1_24 cw1_25 g53 g27 (by decide +kernel) (by decide +kernel)
def w2_13 := fork [] w1_26 w1_27
theorem cw2_13 : Cert w2_13 3 g51 [g53,g54,g55,g56] :=
  pair_cert [] cw1_26 cw1_27 g36 g51 (by decide +kernel) (by decide +kernel)
def w2_14 := fork [] w1_28 w1_29
theorem cw2_14 : Cert w2_14 3 g58 [g57,g58,g59] :=
  pair_cert [] cw1_28 cw1_29 g04 g58 (by decide +kernel) (by decide +kernel)
def w2_15 := fork [false,false,true,false] w1_30 w1_31
theorem cw2_15 : Cert w2_15 3 g18 [] :=
  pair_cert [false,false,true,false] cw1_30 cw1_31 g57 g18 (by decide +kernel) (by decide +kernel)
def w3_0 := fork [] w2_0 w2_1
theorem cw3_0 : Cert w3_0 4 g35 [g01,g02,g03,g04,g05,g06,g07,g08] :=
  pair_cert [] cw2_0 cw2_1 g16 g35 (by decide +kernel) (by decide +kernel)
def w3_1 := fork [] w2_2 w2_3
theorem cw3_1 : Cert w3_1 4 g17 [g09,g10,g11,g12,g13,g14,g15,g16] :=
  pair_cert [] cw2_2 cw2_3 g08 g17 (by decide +kernel) (by decide +kernel)
def w3_2 := fork [] w2_4 w2_5
theorem cw3_2 : Cert w3_2 4 g30 [g17,g18,g19,g20,g21,g22,g23,g24] :=
  pair_cert [] cw2_4 cw2_5 g06 g30 (by decide +kernel) (by decide +kernel)
def w3_3 := fork [] w2_6 w2_7
theorem cw3_3 : Cert w3_3 4 g36 [g25,g26,g27,g28,g29,g30,g31,g32] :=
  pair_cert [] cw2_6 cw2_7 g31 g36 (by decide +kernel) (by decide +kernel)
def w3_4 := fork [] w2_8 w2_9
theorem cw3_4 : Cert w3_4 4 g10 [g33,g34,g35,g36,g37,g38,g39,g40] :=
  pair_cert [] cw2_8 cw2_9 g27 g10 (by decide +kernel) (by decide +kernel)
def w3_5 := fork [] w2_10 w2_11
theorem cw3_5 : Cert w3_5 4 g06 [g41,g42,g43,g44,g45,g46,g47,g48] :=
  pair_cert [] cw2_10 cw2_11 g21 g06 (by decide +kernel) (by decide +kernel)
def w3_6 := fork [] w2_12 w2_13
theorem cw3_6 : Cert w3_6 4 g41 [g49,g50,g51,g52,g53,g54,g55,g56] :=
  pair_cert [] cw2_12 cw2_13 g51 g41 (by decide +kernel) (by decide +kernel)
def w3_7 := fork [] w2_14 w2_15
theorem cw3_7 : Cert w3_7 4 g16 [g57,g58,g59] :=
  pair_cert [] cw2_14 cw2_15 g18 g16 (by decide +kernel) (by decide +kernel)
def w4_0 := fork [false,false,true,false] w3_0 w3_1
theorem cw4_0 : Cert w4_0 5 g15 [g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16] :=
  pair_cert [false,false,true,false] cw3_0 cw3_1 g20 g15 (by decide +kernel) (by decide +kernel)
def w4_1 := fork [] w3_2 w3_3
theorem cw4_1 : Cert w4_1 5 g51 [g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32] :=
  pair_cert [] cw3_2 cw3_3 g36 g51 (by decide +kernel) (by decide +kernel)
def w4_2 := fork [] w3_4 w3_5
theorem cw4_2 : Cert w4_2 5 g11 [g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48] :=
  pair_cert [] cw3_4 cw3_5 g06 g11 (by decide +kernel) (by decide +kernel)
def w4_3 := fork [] w3_6 w3_7
theorem cw4_3 : Cert w4_3 5 g05 [g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59] :=
  pair_cert [] cw3_6 cw3_7 g16 g05 (by decide +kernel) (by decide +kernel)
def w5_0 := fork [] w4_0 w4_1
theorem cw5_0 : Cert w5_0 6 g33 [g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32] :=
  pair_cert [] cw4_0 cw4_1 g51 g33 (by decide +kernel) (by decide +kernel)
def w5_1 := fork [] w4_2 w4_3
theorem cw5_1 : Cert w5_1 6 g08 [g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59] :=
  pair_cert [] cw4_2 cw4_3 g05 g08 (by decide +kernel) (by decide +kernel)
def w6_0 := fork [] w5_0 w5_1
theorem cw6_0 : Cert w6_0 7 g23 [g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59] :=
  pair_cert [] cw5_0 cw5_1 g08 g23 (by decide +kernel) (by decide +kernel)
def explicit := conjugate [false,false,true,false] w6_0
theorem all_leaves : Cert explicit 7 g16 [g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59] :=
  move [false,false,true,false] cw6_0 g16 (by decide +kernel)

theorem explicit_result :
    Blocked (boundary explicit) S ∧ Function.Bijective (Derived.induce 7 (inc explicit)) ∧
    (boundary explicit).ker = old.ker := by
  have h := check all_leaves rfl (by decide +kernel)
  exact ⟨h.1,h.2,same_kernel _⟩
end BK.Square.Tree
