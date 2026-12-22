import SnowdropThreshold

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem snowdrop_prime (bad : PoppyBad e d) (ep : e.Prime)
    (odd : A%2=1) (cp : 0<c) (low : c≤2^L)
    (res : A*e ≡ c [MOD 2^(Nat.log 2 e)]) (large : 574+5*(Nat.log 2 (12*A)+1)<18*Nat.log 2 (Nat.log 2 e)) :
    let s := Nat.log 2 e
    5*s+18*Nat.log 2 s≤5*(e-2*bayWidth d+L)+437 := by
  by_cases small : A≤1
  · have pos : 1≤Nat.log 2 e := Nat.le_log_of_pow_le (by decide) ep.two_le
    exact jacaranda_rational bad ep odd (by omega) (res.of_dvd (pow_dvd_pow 2 (by omega))) low
  have path := quinoa_path bad
  have dp := (quill_facts bad).1.pos
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep fail
  have high := snowdrop_high ⟨n,S,D,free,rfl,fail⟩ H odd (by omega) cp res large
  have := H.dist
  have le : 1≤Nat.log 2 (padicValNat 2 n) := Nat.le_log_of_pow_le (by decide) ep.two_le
  exact jacaranda_record H ep path dp odd high
    (res.of_dvd (pow_dvd_pow 2 (by omega :
      (Nat.log 2 (padicValNat 2 n)+1)/2≤Nat.log 2 (padicValNat 2 n))))
    low (by omega) (by omega)

#print axioms snowdrop_prime

end FiveSeedForest
