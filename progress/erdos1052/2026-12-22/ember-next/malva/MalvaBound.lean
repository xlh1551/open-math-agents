import MalvaTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mlv_table (lo : 15≤T) (hi : T<129) (ph : T%4=3 ∨ T%4=0) : mlvAll T=true := by
  interval_cases T
  · exact mlv_check_15
  · exact mlv_check_16
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_19
  · exact mlv_check_20
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_23
  · exact mlv_check_24
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_27
  · exact mlv_check_28
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_31
  · exact mlv_check_32
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_35
  · exact mlv_check_36
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_39
  · exact mlv_check_40
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_43
  · exact mlv_check_44
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_47
  · exact mlv_check_48
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_51
  · exact mlv_check_52
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_55
  · exact mlv_check_56
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_59
  · exact mlv_check_60
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_63
  · exact mlv_check_64
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_67
  · exact mlv_check_68
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_71
  · exact mlv_check_72
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_75
  · exact mlv_check_76
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_79
  · exact mlv_check_80
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_83
  · exact mlv_check_84
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_87
  · exact mlv_check_88
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_91
  · exact mlv_check_92
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_95
  · exact mlv_check_96
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_99
  · exact mlv_check_100
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_103
  · exact mlv_check_104
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_107
  · exact mlv_check_108
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_111
  · exact mlv_check_112
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_115
  · exact mlv_check_116
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_119
  · exact mlv_check_120
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_123
  · exact mlv_check_124
  · norm_num at ph
  · norm_num at ph
  · exact mlv_check_127
  · exact mlv_check_128

theorem mlv_no (H : MlvRun e d u g m t f x q a) (tp : 15≤t) : False := by
  have odd : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := H.bad
    exact D.residue
  obtain ⟨lo,hi,eq,_⟩ := mlv_rep tp
  have rows := mlv_rows H
  have test := mlv_table lo hi (by omega)
  rw [mlvAll,List.all_eq_true] at test
  have out := test (e%60) (List.mem_range.mpr (by omega))
  rw [if_pos (by omega : e%60%6=1 ∧
    (mlvRep t%4=3 ∧ e%60%4=3 ∨ mlvRep t%4=0 ∧ e%60%4=1))] at out
  apply mlv_terminal H
  apply mlv_reach (i:=0) (s:=66) H tp (by decide)
  simpa only [pow_zero,Nat.mod_one] using out

theorem mlv_bound (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 15≤t) (deep : t+6≤m) :
    jsnTop d (bayWidth d) (bayHeight d) (t+6)≠2^(t+6) := by
  intro head
  obtain ⟨a,run⟩ := mlv_start bad H tp deep head
  exact mlv_no run tp

theorem mlv_upper (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 15≤t) (ek : k=4*((t+5)/4)+1) :
    (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) := by
  have gr := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have ux := H.ux
  have sc := H.scale
  have off := H.offset
  have eqs : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4 := by
    unfold elmDistance
    omega
  have width := (waterlily_room bad eqs).2.2.1
  apply mlv_scale (by omega) H.band.low
  intro head
  have top := mlv_extend H head (by omega : t+6≤bayWidth d-bayHeight d) (by omega) (by intros;omega)
  have deep := (dor_scale bad H (by omega : 16≤t+6) (by omega) top).1
  exact mlv_bound bad H tp (by omega) top

open FiveNoFive FiveSuccessorCatalog

theorem mlv_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let δ := 2*padicValNat 2 n-(4*bayHeight d+2*bayWidth d)
    let k := 4*((δ+16)/8)+1
    24≤δ ∧ (2^k+1)*2^(bayWidth d-bayHeight d)≤2^k*(2^bayWidth d-d) := by
  intro δ k
  have gap := lav_width D free bad upper
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  unfold k δ
  exact ⟨by omega,mlv_upper fail H (by omega) (by omega)⟩

#print axioms mlv_table
#print axioms mlv_no
#print axioms mlv_bound
#print axioms mlv_upper
#print axioms mlv_width

end FiveSeedForest
