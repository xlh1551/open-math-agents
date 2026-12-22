import SedgeHeight
import FiveNoFiveSmallIndexSupport

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem factor_growth (huge : 33≤s) : (62*s)^3<2^s := by
  induction s,huge using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have a : 16*(62*(s+1))≤17*(62*s) := by omega
    have h := Nat.pow_le_pow_left a 3
    rw [mul_pow 16,mul_pow 17] at h
    rw [pow_succ 2 s]
    omega

theorem factor_growth_five (huge : 75≤s) : (392*s)^5<2^s := by
  induction s,huge using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have a : 16*(392*(s+1))≤17*(392*s) := by omega
    have h := Nat.pow_le_pow_left a 5
    rw [mul_pow 16,mul_pow 17] at h
    rw [pow_succ 2 s]
    omega

theorem factor_first (bad : PoppyBad e d) (prime : p.Prime) (dv : p∣e) :
    1777≤p ∧ (p<1987 → p=1777) := by
  have no := reed_exclude bad
  obtain ⟨n,S,D,_,rfl,_⟩ := bad
  have low : p<1987 → p=1777 := by
    intro h
    rcases middle_prime_index D prime dv h with eq|eq
    · exact (no (eq ▸ dv)).elim
    exact eq
  exact ⟨by by_contra! h;have := low (by omega);omega,low⟩

theorem factor_second (bad : PoppyBad e d) (fac : e=e.minFac*r) (large : 1<r) :
    e.minFac≤r.minFac ∧ 1987≤r.minFac := by
  have big := (quill_facts bad).2.2.1
  have hp := Nat.minFac_prime (show e≠1 by omega)
  have hq := Nat.minFac_prime (show r≠1 by omega)
  have hr : r∣e := ⟨e.minFac,fac.trans (mul_comm _ _)⟩
  have dv := (Nat.minFac_dvd r).trans hr
  have le := Nat.minFac_le_of_dvd hq.two_le dv
  have lo := (factor_first bad hp (Nat.minFac_dvd e)).1
  refine ⟨le,?_⟩
  by_contra! h
  have eq := (factor_first bad hq dv).2 h
  have pair : e.minFac*r.minFac∣e := (Nat.mul_dvd_mul_left e.minFac (Nat.minFac_dvd r)).trans
    (dvd_of_eq fac.symm)
  have hit : 1777^2∣e := by rwa [show e.minFac=1777 by omega,eq,←pow_two] at pair
  obtain ⟨n,S,D,_,rfl,_⟩ := bad
  exact index1777_square D hit

#print axioms factor_growth
#print axioms factor_growth_five
#print axioms factor_first
#print axioms factor_second

end FiveSeedForest
