import IsatisBound
import IsatisPrior

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem ist_bound {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    4*bayHeight d+min (e+Nat.log 2 e) (2*bayWidth d+87)≤2*e+15 := by
  intro e
  by_cases good : 4*bayHeight d+Nat.log 2 e≤e+15
  · omega
  have := ist_distance D free (Nat.lt_of_not_ge good)
  unfold e
  omega

theorem ist_edge {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (edge : padicValNat 2 n+1=4*bayHeight d ∨ padicValNat 2 n<524288)
    (near : padicValNat 2 n≤2*bayWidth d+72) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have eq := edge.elim id ((iris_candidate D free).resolve_left bad.not_ge).2.2.2.2.2.1
  have := ist_distance D free bad
  omega

theorem ist_square_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let j := bayWidth d
    2*j+23≤e ∨ (e+27≤2*j ∧ 2^133≤e) := by
  intro e j
  unfold j e
  by_cases high : padicValNat 2 n<2*bayWidth d
  · obtain ⟨_,_,lo,_⟩ :=
      ((hlsPrior_nerine_failure D free pp fac).resolve_left bad.not_ge).2 high
    unfold elmDistance at lo
    exact Or.inr ⟨by omega,(hls_sharp D free bad high pp fac).2.2⟩
  have gain := (hlsPrior_nerine_data D free pp fac).1
  have lo := ((gardenia_data D free).resolve_left bad.not_ge).2.2.2.2.1
  have gap := ist_distance D free bad
  have res : padicValNat 2 n%6=1 := D.residue
  unfold elmDistance at gain
  left
  omega

theorem ist_square_window {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : padicValNat 2 n≤2*bayWidth d+22) (upper : 2*bayWidth d≤padicValNat 2 n+26) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have := ist_square_failure D free pp fac bad
  omega

theorem ist_square_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (near : padicValNat 2 n≤2*bayWidth d+22) (small : padicValNat 2 n<2^133) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have := ist_square_failure D free pp fac bad
  omega

#print axioms ist_bound
#print axioms ist_edge
#print axioms ist_square_failure
#print axioms ist_square_window
#print axioms ist_square_height

end FiveSeedForest
