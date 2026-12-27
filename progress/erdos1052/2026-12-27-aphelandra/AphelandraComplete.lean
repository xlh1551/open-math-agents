import AphelandraDescent
import AphelandraOrder
import AphelandraStart
import AphelandraPayment

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n t Q r : ℕ} {S : Finset ℕ}

theorem aph_other (sq : Squarefree Q) (comp : ¬Q.Prime) (pr : r.Prime) (dv : r∣Q) :
    ∃ u : ℕ,u.Prime ∧ u∣Q ∧ r≠u := by
  obtain ⟨v,eq⟩ := dv
  have ne : v≠1 := by
    intro h
    rw [eq,h,mul_one] at comp
    exact comp pr
  have pu := Nat.minFac_prime ne
  have cut := Nat.minFac_dvd v
  refine ⟨v.minFac,pu,by rw [eq];exact dvd_mul_of_dvd_right cut _,?_⟩
  intro h
  apply Nat.squarefree_iff_prime_squarefree.mp sq r pr
  rw [eq]
  exact Nat.mul_dvd_mul_left r (h.symm ▸ cut)

-- At positive depth t can leave the set of divisors of the exponent.
-- All factors of 2^t+1 still belong to the original forest.
theorem aph_complete (D : Data n S) (large : 17≤padicValNat 2 n) :
    ∃ t Q : ℕ, t≤padicValNat 2 n ∧ t.Prime ∧ 13≤t ∧ t%6=1 ∧
      2^t+1=3*Q ∧ 1<Q ∧ ¬Q.Prime ∧ Squarefree Q ∧ AphSeed n S t ∧
      (∀ p : ℕ,p.Prime → p∣Q →
        p∈forest (ordinary n S) (2^padicValNat 2 n+1) ∧ orderOf (-2:ZMod p)=t ∧ 2*t<p) ∧
      ∃ r u : ℕ, r.Prime ∧ r∣Q ∧ u.Prime ∧ u∣Q ∧ r≠u ∧ r%8=3 ∧
        ∃ z∈S,z%3=2 ∧ z∣r+1 := by
  obtain ⟨a,dv,ap,hi,phase⟩ := aph_start D large
  have ae := Nat.le_of_dvd (by omega : 0<padicValNat 2 n) dv
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  have start := aph_restrict (aph_initial D) odd dv
  obtain ⟨t,le,tp,big,res,seed,comp⟩ := aph_descent D start ap hi phase
  let Q := (2^t+1)/3
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have hit : 3∣2^t+1 := by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow 2 1
  have eq : 2^t+1=3*Q := (Nat.mul_div_cancel' hit).symm
  have gt : 1<Q := by
    have := Nat.pow_le_pow_right (by decide : 0<2) big
    omega
  have sq : Squarefree Q := (aph_squarefree D seed tp.pos).squarefree_of_dvd
    (by rw [eq];exact dvd_mul_left _ _)
  obtain ⟨r,pr,rd,mod,pay⟩ := aph_paid D seed big ot eq
  obtain ⟨u,pu,ud,ne⟩ := aph_other sq comp pr rd
  exact ⟨t,Q,le.trans ae,tp,big,res,eq,gt,comp,sq,seed,fun _ pp d => aph_factor D seed tp ot eq pp d,
    r,u,pr,rd,pu,ud,ne,mod,pay⟩

#print axioms aph_other
#print axioms aph_complete

end FiveSeedForest
