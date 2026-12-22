import VerbenaAvoid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem verbena_both (bad : PoppyBad e d) (bits : d-1=z+2^n*X)
    (lt : z<2^k) (space : 2*k+8≤n) (ok : VerbenaPrime p k)
    (bound : 8*p≤e) :
    (∀ i, i≤k → ¬p∣z/2^i+1) ∧ (∀ b : ℕ, ¬p∣2^b-X%2^b) := by
  have dv := verbena_div bad bits lt space ok bound
  obtain ⟨pp,op,_,_⟩ := ok
  have sm := ulmus_small bad bound
  constructor
  · intro i le fail
    have kill := saffron_avoid bad pp op sm i
    rw [bits,show n=i+(n-i) by omega,pow_add,mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity),add_right_comm] at kill
    exact kill (dvd_add fail (dvd_mul_of_dvd_right dv _))
  intro b fail
  have kill := saffron_tail bad pp op sm n b
  have low := lt.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show k≤n by omega))
  rw [bits,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt low,zero_add] at kill
  have eq : X+(2^b-X%2^b)=2^b*(X/2^b+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_lt X (by positivity : 0<2^b)
    have := Nat.mod_add_div X (2^b)
    omega
  have mul := dvd_add dv fail
  rw [eq] at mul
  rcases pp.dvd_mul.mp mul with tw|yes
  · exact op ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow tw))
  exact kill yes

#print axioms verbena_both

end FiveSeedForest
