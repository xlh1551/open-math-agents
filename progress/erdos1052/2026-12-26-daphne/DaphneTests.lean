import DaphneRange

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dph_mod (R : BtlRun e d u g m t f x q a) (cy : 2^60 ≡ 1 [MOD p]) :
    2^(3*a+1+i+1) ≡ 2^i*dphT a [MOD p] := by
  have dv := (btl_phase R).2.1
  have h := wei_reduce cy (by omega : 0=a%60)
  rw [pow_zero] at h
  have pos : 1≤2^a := Nat.one_le_pow _ _ (by decide)
  have rr : 2*(2^a)^2+2*2^a-1 ≡ 3 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega)]
    exact ((h.pow 2).mul_left 2).add (h.mul_left 2)
  have tt : dphT a ≡ 4 [MOD p] := (h.mul rr).add_right 1
  have ss := wei_reduce cy (by omega : 2=(3*a+2)%60)
  rw [show 3*a+1+i+1=i+(3*a+2) by omega,pow_add]
  exact (ss.trans tt.symm).mul_left _

theorem dph_high (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+i≤m) :
    endiveDigit (dphB d a i%15)=true ∧ (dphB d a i+1)%31≠0 ∧
    (1 ≤ i → dphB d a i%2=0 → dphB d a i%15=0) := by
  obtain ⟨_,eq,tr,hr,_⟩ := btl_survive R
  have tp := R.tp
  have top := (dph_repr R deep).1
  have le : 3*a+1+i≤m := by omega
  have digit := pav_digit R.bad R.main (by omega) le
  have sum := pav_sum R.bad R.main le
  have aa := dph_mod (i:=i) R (by decide : 2^60 ≡ 1 [MOD 15])
  have ab := dph_mod (i:=i) R (by decide : 2^60 ≡ 1 [MOD 31])
  have test := nym_high R.bad R.main (Eq.symm hr) le
  rw [nymHigh,List.all_eq_true] at test
  specialize test 31 (by decide)
  rw [Bool.not_eq_true',beq_eq_false_iff_ne,add_comm 1 (3*a+1+i)] at test
  unfold Nat.ModEq at aa ab
  have be : dphB d a i%15=pavC d (3*a+1+i)%15 := by omega
  refine ⟨be.symm ▸ digit,by omega,?_⟩
  intro start even
  rw [be]
  apply spn_ceven R.bad R.main (by omega) le
  have ev := dvd_mul_of_dvd_left (pow_dvd_pow 2 start) (dphT a)
  rw [pow_succ] at sum
  omega

theorem dph_low (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+i≤m) :
    endiveDigit ((2^((1+i)%12)+15-dphV q m a i%15-1)%15)=true ∧
    (2^((1+i)%12))%7≠dphV q m a i%7 ∧ (7*2^((1+i)%12))%13≠dphV q m a i%13 ∧
    (pavY d m (3*a+2+i)+1+dphV q m a i)%15=2^((1+i)%12)%15 := by
  have low := (dph_repr R deep).2.2
  have dv := (btl_phase R).2.1
  have ph : (1+i)%12=(2*a+1+i)%12 := by omega
  have big := R.main.large
  have W15 : 8*((d-1)/2^u)+1 ≡ 1 [MOD 15] := by
    have res := R.residue
    unfold Nat.ModEq
    omega
  have W7 : 8*((d-1)/2^u)+1 ≡ 1 [MOD 7] := by
    have res := (crn_seven R).2
    unfold Nat.ModEq
    omega
  have W13 : 8*((d-1)/2^u)+1 ≡ 7 [MOD 13] := by
    have res := crn_thirteen R
    unfold Nat.ModEq
    omega
  have d15 := (wei_reduce (by decide : 2^12 ≡ 1 [MOD 15]) ph).mul W15
  have d7 := (wei_reduce (by decide : 2^12 ≡ 1 [MOD 7]) ph).mul W7
  have d13 := (wei_reduce (by decide : 2^12 ≡ 1 [MOD 13]) ph).mul W13
  rw [←low,mul_one] at d15 d7
  rw [←low,mul_comm _ 7] at d13
  have nd7 : ¬7∣pavY d m (3*a+2+i)+1 :=
    saffron_avoid R.bad (by decide) (by decide) (ulmus_small R.bad (by omega)) _
  have nd13 : ¬13∣pavY d m (3*a+2+i)+1 :=
    saffron_avoid R.bad (by decide) (by decide) (ulmus_small R.bad (by omega)) _
  unfold Nat.ModEq at d15 d7 d13
  have dy : endiveDigit (pavY d m (3*a+2+i)%15)=true := endive_digit R.main.band.legal _
  have yd : (2^((1+i)%12)+15-dphV q m a i%15-1)%15=pavY d m (3*a+2+i)%15 := by omega
  rw [yd]
  exact ⟨dy,by omega,by omega,d15⟩

theorem dph_ok (R : BtlRun e d u g m t f x q a) (deep : 3*a+2+i≤m)
    (hit : dphB d a i=dphV q m a i) : crnOK (1+i) (dphB d a i)=true := by
  obtain ⟨digit,high,_⟩ := dph_high R deep
  obtain ⟨dy,d7,d13,_⟩ := dph_low R deep
  rw [←hit] at dy d7 d13
  simp only [crnOK,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨digit,dy⟩,high⟩,d7⟩,d13⟩

#print axioms dph_mod
#print axioms dph_high
#print axioms dph_low
#print axioms dph_ok

end FiveSeedForest
