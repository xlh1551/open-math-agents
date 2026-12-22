import ElderGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ} {r : ℤ}

theorem elder_actual (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : ElderData e d (bayWidth d) (2*bayWidth d-e) t q) :
    2^(e+4-4*bayHeight d)*2^(2*bayWidth d-e)<16*q^2 := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨p,C,m,side,_,_,_,_,_⟩ := dill_data D free fail
  have ed : elmDistance (padicValNat 2 n) (2*bayWidth d)=2*bayWidth d-padicValNat 2 n :=
    by unfold elmDistance;omega
  rw [ed] at side
  rcases side with ⟨_,lo⟩|⟨_,f,x,ux,hi⟩
  · have := lo.split;omega
  have main := hi.main
  rw [←ux] at main
  have od := Nat.odd_iff.mpr hi.odd
  have eq := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_right.mpr od).pow_right (bayWidth d)).symm (main.symm.trans H.main)
  have bound := hi.small.trans_lt hi.below
  have le : p≤q := eq.le_of_lt_add (by omega)
  have high := (endive_width D free fail upper).1
  exact (elder_lower hi ux (by omega : padicValNat 2 n+4-4*bayHeight d+4*bayHeight d=
    padicValNat 2 n+4)).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))

theorem elder_upper (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (res : (2:ℤ)^(e/2) ≡ r [ZMOD e]) :
    let u := 2*bayWidth d-e
    let t := (u+1)/2
    let g := e+4-4*bayHeight d
    180 < |r| ∧ ((e:ℤ)≤2^u+(1-2^t*r)^2 ∨
      ((2:ℤ)^t≤4*r^2 ∧ (2:ℤ)^g<4608*r^8)) := by
  intro u t g
  obtain ⟨q,H⟩ := elder_data bad upper
  have big := elder_large H res
  refine ⟨big,?_⟩
  by_cases large : (e:ℤ)≤2^u+(1-2^t*r)^2
  · exact Or.inl large
  have eq := elder_eq (H.residue r res) H.small (lt_of_not_ge large)
  exact Or.inr ⟨elder_range H eq,elder_growth H eq (elder_actual bad upper H) big⟩

theorem elder_height (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d)
    (res : (2:ℤ)^(padicValNat 2 n/2) ≡ r [ZMOD padicValNat 2 n])
    (sm : |r|≤180) : 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact (elder_upper ⟨n,S,D,free,rfl,fail⟩ upper res).1.not_ge sm

#print axioms elder_actual
#print axioms elder_upper
#print axioms elder_height

end FiveSeedForest
