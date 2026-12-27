import QuesneliaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M P N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def qsnFactors (A X : ℕ) : Finset ℕ :=
  if 0<X ∧ X<2^(8*A) then X.primeFactors.filter (fun p => 2^A≤p) else ∅

theorem qsn_mem_factors (ep : e.Prime) (big : 2^A≤e) (dvd : e∣X)
    (pos : 0<X) (lt : X<2^(8*A)) : e∈qsnFactors A X := by
  rw [qsnFactors,if_pos ⟨pos,lt⟩]
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ep,dvd,pos.ne'⟩,big⟩

theorem qsn_factors_card (A X : ℕ) : (qsnFactors A X).card≤7 := by
  unfold qsnFactors
  split
  · rename_i ok
    let T := X.primeFactors.filter (fun p => 2^A≤p)
    change T.card≤7
    by_contra! many
    have sub : T⊆X.primeFactors := filter_subset _ _
    have dv := (Finset.prod_dvd_prod_of_subset T X.primeFactors
      (fun p => p) sub).trans (Nat.prod_primeFactors_dvd X)
    have bound : 2^(8*A)≤X := by
      calc
        _ = (2^A)^8 := by rw [mul_comm 8 A,pow_mul]
        _ ≤ (2^A)^T.card := Nat.pow_le_pow_right (by positivity) many
        _ = ∏ _p ∈ T, 2^A := (prod_const _).symm
        _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun _ hp => (mem_filter.mp hp).2)
        _ ≤ X := Nat.le_of_dvd ok.1 dv
    exact ok.2.not_ge bound
  simp

theorem qsn_small_log (ka : K≤A) (pp : p.Prime) (rp : r.Prime)
    (fac : e=p*r) (lt : p<2^A) (gap : r-2*p≤A+K) : Nat.log 2 e≤2*A+1 := by
  have rt : r<2^(A+2) := by
    have := qsn_gap ka
    rw [pow_add]
    omega
  rw [fac]
  have hi := Nat.mul_lt_mul_of_lt_of_lt lt rt
  rw [←pow_add,show A+(A+2)=2*A+1+1 by omega] at hi
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.mul_pos pp.pos rp.pos).ne' hi)

#print axioms qsn_mem_factors
#print axioms qsn_factors_card
#print axioms qsn_small_log

end FiveSeedForest
