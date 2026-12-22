import HeliotropeOdd

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem helio_cut (ix : Ivy D) (lp : 1≤L) (ap : 1≤A) (atop : A≤2^(L-1))
    (lo : D+1 ≡ A [MOD 2^L]) : ∃ x, Ivy x ∧ D+1=A+2^L*x := by
  have low : D ≡ A-1 [MOD 2^L] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel ap]
  have small : A-1<2^L := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show L-1≤L by omega)
    omega
  have rm : D%2^L=A-1 := (show D%2^L=(A-1)%2^L from low).trans (Nat.mod_eq_of_lt small)
  have eq := Nat.mod_add_div D (2^L)
  rw [rm] at eq
  generalize D/2^L=x at eq
  have read : D/2^(L-1)=2*x := by
    rw [←eq,show 2^L=2^(L-1)*2 by rw [←pow_succ,Nat.sub_add_cancel lp],mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (show A-1<2^(L-1) by omega),zero_add]
  refine ⟨x,lantana_cut ix read,?_⟩
  omega

theorem helio_even (ix : Ivy D) (vp : 4≤v) (lp : 1≤L)
    (al : a<L) (lb : L<a+v) (sum : 2^a=1+(1+2^v)*H)
    (root : (1+2^v)*(D+1) ≡ 1+2^L [MOD 2^(L+1)]) :
    ∃ A x, (1+2^v)*A=1+2^(a+v) ∧ Ivy x ∧ D+1=A+2^L*x := by
  let A := 2^a-H
  have lm : H<2^a := by rw [sum];nlinarith only [Nat.zero_le (2^v*H)]
  have ae : A+H=2^a := Nat.sub_add_cancel lm.le
  have id : (1+2^v)*A=1+2^(a+v) := by
    rw [pow_add]
    nlinarith only [sum,congrArg ((1+2^v)*·) ae]
  have top : 2^a≤2^(L-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have odd : Odd (1+2^v) := Nat.odd_iff.mpr (by
    have := dvd_pow_self 2 (by omega : v≠0);omega)
  have low : D+1 ≡ A [MOD 2^L] := by
    apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right _).symm
    rw [id]
    refine (root.of_dvd (pow_dvd_pow 2 (show L≤L+1 by omega))).trans ?_
    exact ((dvd_refl (2^L)).modEq_zero_nat.trans
      (pow_dvd_pow 2 lb.le).zero_modEq_nat).add_left 1
  obtain ⟨x,hx,eq⟩ := helio_cut ix lp (by omega : 1≤A) (by omega) low
  exact ⟨A,x,id,hx,eq⟩

#print axioms helio_cut
#print axioms helio_even

end FiveSeedForest
