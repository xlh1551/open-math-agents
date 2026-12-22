import VerbenaWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def VerbenaPrime (p k : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≤k+10 ∧
  ∀ a : Fin p, a.val=0 ∨ ∃ i : Fin (p-1), (a.val+2^i.val)%p=0

theorem verbena_div (bad : PoppyBad e d) (bits : d-1=z+2^n*X)
    (lt : z<2^k) (space : 2*k+8≤n) (ok : VerbenaPrime p k)
    (bound : 8*p≤e) : p∣X := by
  obtain ⟨pp,op,le,cycle⟩ := ok
  have pos := pp.two_le
  have eq : (d-1)/2^k=2^(n-k)*X := by
    rw [bits,show 2^n=2^k*2^(n-k) by rw [←pow_add,show k+(n-k)=n by omega],mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add]
  have cv : ∀ a : Fin p, a.val=0 ∨ ∃ i : Fin (p-2+1), (a.val+2^i.val)%p=0 := by
    rwa [show p-2+1=p-1 by omega]
  have dv := ursinia_gap bad pp op bound cv eq
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)
  rcases pp.dvd_mul.mp dv with tw|yes
  · exact (op ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow tw))).elim
  exact yes

#print axioms verbena_div

end FiveSeedForest
