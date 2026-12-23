import QuisqualisSearch

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qis_prefix (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (deep : k≤m) :
    (d-1)/2^(bayWidth d-bayHeight d-k) =
      2^k*(2^bayHeight d-2)+pavC d k := by
  have fit := deep.trans (nym_data bad H).2.1
  have hj := H.main.hc
  have hp := H.main.high
  have two := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤bayHeight d)
  rw [pow_one] at two
  have eq := H.band.sum
  generalize hx : 2^bayWidth d-d=D at eq
  rw [show bayWidth d=k+bayHeight d+(bayWidth d-bayHeight d-k) by omega,pow_add 2 (k+_)] at eq
  have fl := endive_floor H.band.pos eq (by positivity)
  have plus := pav_sum bad H deep
  unfold jsnTop at plus
  rw [hx,pow_succ] at plus
  rw [pow_add] at fl
  have z := congrArg (2^k*·) (Nat.sub_add_cancel two)
  rw [mul_add] at z
  omega

theorem qis_strip (bad : PoppyBad e d) (test : jncPrimitive p) (sz : 8*p≤e)
    (n : ℕ) (long : p-2≤n) (eq : (d-1)/2^j=2^n*B) : p∣B := by
  have cycle := jnc_cycle test
  obtain ⟨pr,oddp,_,_⟩ := test
  have hit := ursinia_gap bad pr oddp sz cycle eq
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 long) _)
  rcases pr.dvd_mul.mp hit with tw|dv
  · exact (oddp ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow tw))).elim
  exact dv

theorem qis_prime (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0)
    (test : jncPrimitive p) (sz : 8*p≤e) (left : p-2≤a) (right : t+(p-2)≤2*a+2) :
    p∣2^bayHeight d-2 ∧ p∣pavC d t ∧ p∣pavY d m t := by
  have room := qis_room bad H tp floor cap zero
  have deep := right.trans room.le
  have initial := qis_prefix bad H (by omega : a≤m)
  rw [zero,add_zero] at initial
  have base := qis_strip bad test sz a left initial
  obtain ⟨_,c,_,y⟩ := qis_double bad H tp floor cap zero right deep
  have last := qis_prefix bad H deep
  rw [c,pow_add,mul_comm (2^t),mul_assoc,←mul_add] at last
  have sum := qis_strip bad test sz (p-2) le_rfl last
  have low := qis_strip bad test sz (p-2) le_rfl y
  exact ⟨base,(Nat.dvd_add_iff_right (dvd_mul_of_dvd_right base (2^t))).mpr sum,low⟩

theorem qis_avoid (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (pr : p.Prime) (oddp : p≠2) (sz : 8*p≤e) (base : p∣2^bayHeight d-2) (deep : i≤m) :
    (pavC d i+1)%p≠0 := by
  intro hit
  apply saffron_avoid bad pr oddp (ulmus_small bad sz) (bayWidth d-bayHeight d-i)
  rw [qis_prefix bad H deep,add_assoc]
  exact dvd_add (dvd_mul_of_dvd_right base _) (Nat.dvd_of_mod_eq_zero hit)

#print axioms qis_prefix
#print axioms qis_strip
#print axioms qis_prime
#print axioms qis_avoid

end FiveSeedForest
