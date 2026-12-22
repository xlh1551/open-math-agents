import MyrtleData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem myrtle_log_bound (pos : 0<p) (le : a≤Nat.log 2 p+1) :
    2^a≤2*p := by
  apply (Nat.pow_le_pow_right (by decide : 0<2) le).trans
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 pos.ne')

theorem myrtle_log {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r) (near : p<r) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let g := r-p
    2*g≤Nat.log 2 p+1 →
    (u+g≤Nat.log 2 p+1 ∨ (2*j≤e ∧ u+3*g≤Nat.log 2 (p^2)+1)) →
    4*h+Nat.log 2 e≤e+15 := by
  intro e j h u g small win
  apply myrtle_data D free pp rp fac near (show r=p+g by unfold g;omega)
    (myrtle_log_bound pp.pos small)
  rcases win with lo|⟨left,lo⟩
  · exact Or.inl (myrtle_log_bound pp.pos lo)
  exact Or.inr ⟨left,myrtle_log_bound (pow_pos pp.pos 2) lo⟩

#print axioms myrtle_log_bound
#print axioms myrtle_log

end FiveSeedForest
