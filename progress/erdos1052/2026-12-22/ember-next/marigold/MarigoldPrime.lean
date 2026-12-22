import MarigoldDistance

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P X Y α β c : ℤ}

theorem marigold_record (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k)
    (odd : A%2=1) (res : (A:ℤ)*e ≡ c [ZMOD 2^(Nat.log 2 e)])
    (rp : 16≤R) (large : 2^(16*R)≤Nat.log 2 e)
    (pr : A≤R) (kr : 2*k≤R) (qr : 4*(3*(A:ℤ)-c*k).natAbs<R) : False := by
  obtain ⟨X,P,xv,pa,op,oq,inv⟩ := marigold_signed H odd res
  let w := Nat.log 2 e/2
  let t := u-2*w
  have sc : u=t+2*w := by have := H.dist;unfold t w;omega
  exact marigold_obstruction bad H rp large xv rfl sc (marigold_tiny H kr rfl sc)
    oq op (by omega) qr inv

theorem marigold_high (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) h u g m q k) {c : ℕ}
    (odd : A%2=1) (cp : 0<c) (res : A*e ≡ c [MOD 2^(Nat.log 2 e)])
    (large : 2^(256*A)≤Nat.log 2 e) : 5*A≤c*k := by
  by_contra! low
  have ap : 0<A := by omega
  have := Nat.le_mul_of_pos_left k cp
  have md := Int.natCast_modEq_iff.mpr res
  push_cast at md
  apply marigold_record bad H odd md (R:=16*A) (by omega)
    (by rw [show 16*(16*A)=256*A by omega];exact large) (by omega) (by omega)
  rw [←Int.natCast_mul]
  omega

theorem marigold_prime (bad : PoppyBad e d) (ep : e.Prime) {c : ℕ}
    (odd : A%2=1) (cp : 0<c) (low : c≤2^L)
    (res : A*e ≡ c [MOD 2^(Nat.log 2 e)]) (large : 2^(256*A)≤Nat.log 2 e) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+437 := by
  have path := quinoa_path bad
  have dp := (quill_facts bad).1.pos
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep fail
  have high := marigold_high ⟨n,S,D,free,rfl,fail⟩ H odd cp res large
  have := H.dist
  have le : 1≤Nat.log 2 (padicValNat 2 n) := Nat.le_log_of_pow_le (by decide) ep.two_le
  exact jacaranda_record H ep path dp odd high
    (res.of_dvd (pow_dvd_pow 2 (by omega :
      (Nat.log 2 (padicValNat 2 n)+1)/2≤Nat.log 2 (padicValNat 2 n))))
    low (by omega) (by omega)

#print axioms marigold_record
#print axioms marigold_high
#print axioms marigold_prime

end FiveSeedForest
