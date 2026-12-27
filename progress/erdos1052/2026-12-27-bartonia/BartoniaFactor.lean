import BartoniaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b : ℕ} {S : Finset ℕ}

def btoH (f : ℕ) := (2^(5*f)+1)/(2^f+1)/11

noncomputable def btoCost (n : ℕ) (S : Finset ℕ) (f : ℕ) :=
  oddCost S (forest (ordinary n S) (btoH f))

theorem bto_form (D : Data n S) (seed : ArnSeed n S f) :
    2^(5*f)+1=(2^f+1)*(11*btoH f) := by
  have odd := (by decide : Odd (5:ℕ)).mul seed.odd
  obtain ⟨G,hg⟩ := aty_lift odd (dvd_mul_left f 5)
  have hit := aty_lift odd (dvd_mul_right 5 f)
  have dv : 11∣2^(5*f)+1 := dvd_trans (by decide : 11∣2^5+1) hit
  rw [hg] at dv
  have gp := ((show Nat.Prime 11 by decide).dvd_mul.mp dv).resolve_left
    (seed.base.clean _ (bap_eleven D))
  unfold btoH
  rw [hg,Nat.mul_div_cancel_left _ (Nat.succ_pos _),Nat.mul_div_cancel' gp]

theorem bto_factor (D : Data n S) (seed : ArnSeed n S f) :
    btoH f∣2^(5*f)+1 := by
  rw [bto_form D seed]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem bto_square (D : Data n S) (seed : ArnSeed n S t) (split : t=5*f+2)
    (qp : (arnU t).Prime) (all : ∀ a : ℕ,a∣f → a%6=1) :
    Squarefree (2^(5*f)+1) := by
  have tp : 0<t := by omega
  have qo := aph_ordinary D tp seed.base.dvd seed.base.clean qp (arn_factor seed.odd)
  obtain ⟨qm,q2,qs⟩ := mem_filter.mp qo
  have res := D.simpleResidue _ qm q2 (simple D qp q2 (Nat.dvd_of_mem_primeFactors qm) qs)
  have succ := (aph_shift D seed.base tp qp (arn_identity seed.odd)).2
  have scale : 4*(2^(5*f)+1)=3*(arnU t+1) := by
    have h := arn_identity seed.odd
    rw [show 2^t=2^(5*f)*2^2 by rw [split,pow_add]] at h
    omega
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r rp twice
  have hit := (dvd_mul_right r r).trans twice
  by_cases rm : r∈S
  · rw [bto_base D all rm hit] at twice
    exact bto_eleven all twice
  have f6 := all f dvd_rfl
  have ev := dvd_pow_self 2 (show 5*f≠0 by omega)
  have r2 : r≠2 := by intro h;rw [h] at hit;omega
  have price := dvd_mul_of_dvd_right twice 4
  rw [scale,←sq] at price
  have r3 : r≠3 := by intro h;rw [h] at price;omega
  have co := (rp.coprime_iff_not_dvd.mpr (show ¬r∣3 from fun h =>
    r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp h))).pow_left 2
  have two := (Nat.coprime_two_right.mpr (rp.odd_of_ne_two r2)).pow_left 2
  exact rm ((D.repeated r).mpr
    ⟨rp,r2,two.dvd_of_dvd_mul_left ((co.dvd_of_dvd_mul_left price).trans succ)⟩)

#print axioms bto_form
#print axioms bto_factor
#print axioms bto_square

end FiveSeedForest
