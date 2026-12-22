import GingerPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ginger_apart (i : ℕ) (code : k%120=90) :
    k+38≤2^i ∨ 2^i+26≤k := by
  by_cases small : i<3
  · interval_cases i <;> norm_num <;> omega
  have ev : 8∣2^i := pow_dvd_pow 2 (by omega : 3≤ i)
  have v := nerine_cycle i
  have z := Nat.mod_lt i (by decide : 0<4)
  have opts : 2^i%15=1 ∨ 2^i%15=2 ∨ 2^i%15=4 ∨ 2^i%15=8 := by
    rw [v]
    interval_cases i%4 <;> decide
  have r : 2^i%120=8 ∨ 2^i%120=16 ∨ 2^i%120=32 ∨ 2^i%120=64 := by
    rcases opts with h|h|h|h <;> omega
  omega

theorem ginger_close (pos : 0<e) (near : Nat.log 2 e+3≤u)
    (fail : u≤Nat.log 2 e+23)
    (left : 4194304*e≤4194304*2^a+e) (right : 4194304*2^a≤4194304*e+e) :
    2^u≤e*2^(u-a)+2*e ∧ e*2^(u-a)≤2^u+2*e := by
  have base := Nat.pow_log_le_self 2 pos.ne'
  have al : Nat.log 2 e≤a := by
    by_contra! low
    have b := (Nat.pow_le_pow_right (by decide : 0<2)
      (show a+1≤Nat.log 2 e by omega)).trans base
    rw [pow_succ] at b;omega
  have ah : a≤Nat.log 2 e+1 := by
    by_contra! high
    have b := Nat.pow_le_pow_right (by decide : 0<2)
      (show Nat.log 2 e+1+1≤a by omega)
    rw [pow_succ] at b
    have := Nat.lt_pow_succ_log_self (by decide : 1<2) e
    omega
  have small : 2^(u-a)≤8388608 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : u-a≤23)
  have bound := Nat.mul_le_mul_left e small
  have eq : 2^a*2^(u-a)=2^u := by rw [←pow_add,show a+(u-a)=u by omega]
  have l := Nat.mul_le_mul_right (2^(u-a)) left
  have r := Nat.mul_le_mul_right (2^(u-a)) right
  rw [mul_assoc,add_mul,mul_assoc 4194304 (2^a),eq] at l
  rw [mul_assoc,eq,add_mul,mul_assoc 4194304 e] at r
  omega

theorem ginger_one_mod (H : GingerRecord e d j h u g m q k) (res : e%6=1)
    (five : e%5≠0) (phase : e%8=1) (large : 21≤Nat.log 2 e)
    (left : 4194304*e≤4194304*2^a+e) (right : 4194304*2^a≤4194304*e+e) :
    Nat.log 2 e+24≤u := by
  by_contra! fail
  have cap := H.cap
  have sc := H.scale
  have pos : 0<e := by omega
  have base := Nat.pow_log_le_self 2 pos.ne'
  obtain ⟨l,r⟩ := ginger_close pos H.dist (by omega) left right
  have qp := H.upper
  have qu := Nat.pow_le_pow_right (by decide : 0<2) (show m≤Nat.log 2 e+5 by omega)
  have vu := Nat.pow_le_pow_right (by decide : 0<2) (show (u+3)/2≤Nat.log 2 e+2 by omega)
  rw [pow_add] at qu vu
  have sp := H.witness.lower.split
  have code := H.witness.exactK.trans
    ((xenon_table res five (by omega : u%2=1)).1 phase)
  have rel := (H.witness.eq.resolve_right (by rintro ⟨v,_⟩;omega)).2
  rcases ginger_apart (u-a) code with lhs|rhs
  · have cmp := Nat.mul_le_mul_left e lhs
    rw [mul_add] at cmp
    omega
  have cmp := Nat.mul_le_mul_left e rhs
  rw [mul_add] at cmp
  clear * - cmp l pos rel
  have vp : 0<2^((u+3)/2) := by positivity
  omega

open FiveNoFive FiveSuccessorCatalog

theorem ginger_range_one {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (a : ℕ) :
    let e := padicValNat 2 n
    let j := bayWidth d
    e%8=1 → 4194304*e≤4194304*2^a+e → 4194304*2^a≤4194304*e+e →
      4*bayHeight d+Nat.log 2 e≤e+15 ∨ 2*j+Nat.log 2 e+24≤e := by
  intro e j phase left right
  by_cases ok : 4*bayHeight d+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep (Nat.lt_of_not_ge ok)
  have five : e%5≠0 := fun h => no_five_index D (Nat.dvd_of_mod_eq_zero h)
  have odd := H.odd
  have cap := H.cap
  have grade := H.grade
  have low := ((gardenia_data D free).resolve_left ok).2.2.2.2.1
  have := ginger_one_mod H D.residue five phase (by omega) left right
  right
  unfold e j
  omega

#print axioms ginger_apart
#print axioms ginger_close
#print axioms ginger_one_mod
#print axioms ginger_range_one

end FiveSeedForest
