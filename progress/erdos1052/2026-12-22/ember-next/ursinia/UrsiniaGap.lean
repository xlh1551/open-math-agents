import TulipWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_gap (bad : PoppyBad e d) (pp : p.Prime) (op : p≠2) (small : 8*p≤e)
    (cycle : ∀ a : Fin p, a.val=0 ∨ ∃ i : Fin (k+1), (a.val+2^i.val)%p=0)
    (eq : (d-1)/2^j=B) (gap : 2^k∣B) : p∣B := by
  rcases cycle ⟨B%p,Nat.mod_lt B pp.pos⟩ with z|⟨i,hi⟩
  · exact Nat.dvd_of_mod_eq_zero z
  have dv : 2^i.val∣B := (pow_dvd_pow 2 (by have := i.isLt;omega : i.val≤k)).trans gap
  have hit : p∣B+2^i.val := by
    apply Nat.dvd_of_mod_eq_zero
    change (B%p+2^i.val)%p=0 at hi
    rwa [Nat.mod_add_mod] at hi
  have kill := saffron_tail bad pp op (ulmus_small bad small) j i.val
  rw [eq] at kill
  rw [show B+2^i.val=2^i.val*(B/2^i.val+1) by
    rw [mul_add,Nat.mul_div_cancel' dv,mul_one]] at hit
  rcases pp.dvd_mul.mp hit with tw|yes
  · exact (op ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow tw))).elim
  exact (kill yes).elim

theorem ursinia_eleven (bad : PoppyBad e d) (eq : (d-1)/2^j=B) (gap : 2^9∣B) :
    11∣B :=
  ursinia_gap bad (by decide) (by decide) (by have := (quill_facts bad).2.2.1;omega)
    (by decide +kernel) eq gap

#print axioms ursinia_gap
#print axioms ursinia_eleven

end FiveSeedForest
