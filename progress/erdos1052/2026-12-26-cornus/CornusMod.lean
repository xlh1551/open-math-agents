import CornusResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def crnOK (i b : ℕ) : Bool :=
  endiveDigit (b%15) && endiveDigit ((2^(i%12)+15-b%15-1)%15) &&
  ((b+1)%31 != 0) && ((2^(i%12))%7 != b%7) && ((7*2^(i%12))%13 != b%13)

theorem crn_high (R : BtlRun e d u g m t f x q a) (deep : a+1+i≤m)
    (top : jsnTop d (bayWidth d) (bayHeight d) (a+i)+1+b=2^i*(2^a+1)) :
    endiveDigit (b%15)=true ∧ (b+1)%31≠0 := by
  obtain ⟨_,eq,tr,hr,_⟩ := btl_survive R
  have tp := R.tp
  have le : a+i≤m := by omega
  have digit := pav_digit R.bad R.main (by omega) le
  have sum := pav_sum R.bad R.main le
  rw [pow_succ'] at sum
  rw [mul_add,mul_one,←pow_add,add_comm i a] at top
  have div := R.dv
  have aa : 2^(a+i) ≡ 2^i [MOD 15] := by
    have md := (wei_reduce (by decide : 2^4 ≡ 1 [MOD 15]) (by omega : 0=a%4)).mul_right (2^i)
    rwa [←pow_add,pow_zero,one_mul] at md
  have ab : 2^(a+i) ≡ 2^i [MOD 31] := by
    have md := (wei_reduce (by decide : 2^5 ≡ 1 [MOD 31]) (by omega : 0=a%5)).mul_right (2^i)
    rwa [←pow_add,pow_zero,one_mul] at md
  have test := nym_high R.bad R.main (Eq.symm hr) le
  rw [nymHigh,List.all_eq_true] at test
  specialize test 31 (by decide)
  rw [Bool.not_eq_true',beq_eq_false_iff_ne,add_comm 1 (a+i),pow_succ'] at test
  unfold Nat.ModEq at aa ab
  have be : b%15=pavC d (a+i)%15 := by omega
  exact ⟨be.symm ▸ digit,by omega⟩

theorem crn_ok (R : BtlRun e d u g m t f x q a) (deep : a+1+i≤m)
    (top : jsnTop d (bayWidth d) (bayHeight d) (a+i)+1+b=2^i*(2^a+1))
    (low : pavY d m (a+1+i)+1+b=2^i*(8*((d-1)/2^u)+1)) :
    crnOK i b=true := by
  obtain ⟨digit,high⟩ := crn_high R deep top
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
  have d15 := (wei_reduce (by decide : 2^12 ≡ 1 [MOD 15]) (rfl : i%12=i%12)).mul W15
  have d7 := (wei_reduce (by decide : 2^12 ≡ 1 [MOD 7]) (rfl : i%12=i%12)).mul W7
  have d13 := (wei_reduce (by decide : 2^12 ≡ 1 [MOD 13]) (rfl : i%12=i%12)).mul W13
  rw [←low,mul_one] at d15 d7
  rw [←low,mul_comm _ 7] at d13
  have nd7 : ¬7∣pavY d m (a+1+i)+1 :=
    saffron_avoid R.bad (by decide) (by decide) (ulmus_small R.bad (by omega)) _
  have nd13 : ¬13∣pavY d m (a+1+i)+1 :=
    saffron_avoid R.bad (by decide) (by decide) (ulmus_small R.bad (by omega)) _
  unfold Nat.ModEq at d15 d7 d13
  have dy : endiveDigit (pavY d m (a+1+i)%15)=true := endive_digit R.main.band.legal _
  have yd : (2^(i%12)+15-b%15-1)%15=pavY d m (a+1+i)%15 := by omega
  simp only [crnOK,Bool.and_eq_true,bne_iff_ne,yd]
  exact ⟨⟨⟨⟨digit,dy⟩,high⟩,by omega⟩,by omega⟩

#print axioms crn_high
#print axioms crn_ok

end FiveSeedForest
