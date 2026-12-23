import OleariaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def pavC (d k : ℕ) : ℕ :=
  2^(k+1)-1-jsnTop d (bayWidth d) (bayHeight d) k

theorem pav_sum (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (deep : k≤m) :
    pavC d k + (jsnTop d (bayWidth d) (bayHeight d) k+1) = 2^(k+1) := by
  have fit := deep.trans (nym_data bad H).2.1
  have cap : jsnTop d (bayWidth d) (bayHeight d) k<2^(k+1) := by
    unfold jsnTop
    rw [Nat.div_lt_iff_lt_mul (by positivity),pow_succ',mul_assoc,←pow_add,Nat.add_sub_of_le fit]
    exact H.band.high
  unfold pavC
  omega

theorem pav_digit (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (start : 2≤k) (deep : k≤m) :
    endiveDigit (pavC d k%15)=true := by
  have a := ole_high bad H rfl start deep
  rw [oleHigh,Bool.and_eq_true] at a
  have eq := pav_sum bad H deep
  rw [endive_diff (congrArg (·%15) eq : pavC d k + (jsnTop d (bayWidth d) (bayHeight d) k+1) ≡
    2^(k+1) [MOD 15])] at a
  exact a.1

theorem pav_child (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (deep : k+1≤m) :
    ∃ b∈[0,1], pavC d (k+1)=2*pavC d k+b := by
  obtain ⟨b,bb,eq⟩ := jsn_child (y:=2^bayWidth d-d) (deep.trans (nym_data bad H).2.1)
  change jsnTop d (bayWidth d) (bayHeight d) (k+1)=
    2*jsnTop d (bayWidth d) (bayHeight d) k+b at eq
  have one := pav_sum bad H (show k≤m by omega)
  have two := pav_sum bad H deep
  rw [pow_succ' 2 (k+1)] at two
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
  refine ⟨1-b,?_,by omega⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem pav_below (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (deep : a≤m) (zero : pavC d a=0)
    (lk : k≤a) : pavC d k=0 := by
  induction a,lk using Nat.le_induction with
  | base => exact zero
  | succ i hi ih =>
    obtain ⟨b,_,eq⟩ := pav_child bad H deep
    exact ih (by omega) (by omega)

theorem pav_above (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (deep : k≤m) (zero : pavC d a=0)
    (lk : a≤k) : pavC d k<2^(k-a) := by
  induction k,lk using Nat.le_induction with
  | base => simp [zero]
  | succ i hi ih =>
    obtain ⟨b,bb,eq⟩ := pav_child bad H deep
    have step := ih (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
    rw [show i+1-a=i-a+1 by omega,pow_succ']
    omega

theorem pav_upper (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (deep : a≤m) (nz : pavC d a≠0) :
    2^a*(2^bayWidth d-d)<(2^(a+1)-1)*2^(bayWidth d-bayHeight d) := by
  have fit := deep.trans (nym_data bad H).2.1
  have lt : jsnTop d (bayWidth d) (bayHeight d) a < 2^(a+1)-1 := by
    unfold pavC at nz
    omega
  have hit := (Nat.div_lt_iff_lt_mul (by positivity :
    0<2^(bayWidth d-bayHeight d-a))).mp lt
  have scaled := Nat.mul_lt_mul_of_pos_left hit (by positivity : 0<(2:ℕ)^a)
  rwa [mul_left_comm,←pow_add,Nat.add_sub_of_le fit] at scaled

#print axioms pav_sum
#print axioms pav_digit
#print axioms pav_child
#print axioms pav_below
#print axioms pav_above
#print axioms pav_upper

end FiveSeedForest
