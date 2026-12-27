import IsatisSquare
import IsatisLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def istStart (l m p : ℕ) : Bool :=
  let F := p^2/2^(m+2)
  decide (3≤m) && istReady m F &&
    (let q := istQ F
     decide (2^(m+2)*(q-1)<(p+1)^2) && decide (q<2^m) &&
     (List.range ((2*m+2)/6)).any fun i =>
       let u := (4*l+2*m+1)%6+6*i
       decide (u+3≤2*m) && (q%120 == istResidue m u) &&
         istSquares l m q u && istLift q u 82 0 0)

theorem ist_start (H : IstData e d j h u m q) (hl : l=h%60) :
    istStart l m (jsnTop d j h m)=true := by
  obtain ⟨ready,exactQ,hi⟩ := ist_gate H rfl
  obtain ⟨i,hi',eq⟩ := ist_choose H hl
  simp only [istStart,exactQ,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨H.deep,ready⟩,⟨hi,H.upper⟩,List.any_eq_true.mpr ⟨i,hi',?_⟩⟩
  simp only [eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨H.gap,ist_phase H⟩,ist_squares H hl⟩,?_⟩
  simpa only [pow_zero,Nat.mod_one] using ist_lift (i:=0) (s:=82) H H.room

#print axioms ist_start

end FiveSeedForest
