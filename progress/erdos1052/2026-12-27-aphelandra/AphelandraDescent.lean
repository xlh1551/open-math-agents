import AphelandraReach

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t : ℕ} {S : Finset ℕ}

theorem aph_step (D : Data n S) (seed : AphSeed n S t) (big : 13≤t)
    (res : t%6=1) (prime : Nat.Prime ((2^t+1)/3)) :
    ∃ p : ℕ,5*p+2≤t ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ AphSeed n S p := by
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have hit : 3∣2^t+1 := by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow 2 1
  have eq := (Nat.mul_div_cancel' hit).symm
  have shifted := (aph_shift D seed (by omega) prime eq).2
  obtain ⟨f,split,low,fr,no,seven,all⟩ := aph_split D shifted eq big res
  have child := aph_reach D seed (by omega) prime eq split fr no
  let p := f.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : f≠1)
  have dv : p∣f := Nat.minFac_dvd f
  have high := Nat.le_of_dvd (by omega : 0<f) dv
  have rp := all p dv
  have ne : p≠7 := fun h => seven (h ▸ dv)
  have two := pp.two_le
  exact ⟨p,by omega,pp,by omega,rp,aph_restrict child (Nat.odd_iff.mpr (by omega)) dv⟩

theorem aph_descent (D : Data n S) (seed : AphSeed n S t) (pr : Nat.Prime t)
    (big : 13≤t) (res : t%6=1) :
    ∃ p : ℕ,p≤t ∧ p.Prime ∧ 13≤p ∧ p%6=1 ∧ AphSeed n S p ∧ ¬Nat.Prime ((2^p+1)/3) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases prime : Nat.Prime ((2^t+1)/3)
    · obtain ⟨p,smaller,pp,low,rp,child⟩ := aph_step D seed big res prime
      obtain ⟨a,le,rest⟩ := ih p (by omega) child pp low rp
      exact ⟨a,by omega,rest⟩
    exact ⟨t,le_rfl,pr,big,res,seed,prime⟩

#print axioms aph_step
#print axioms aph_descent

end FiveSeedForest
