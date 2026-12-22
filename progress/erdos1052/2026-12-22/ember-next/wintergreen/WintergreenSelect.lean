import WintergreenLabel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem winter_select (H : DaffodilData j u l f D R q B k) (large : 4*f+3<l)
    (long : a+f+4≤b) (bl : b≤l) :
    ∃y t : ℕ, y+t=l ∧ a+t+2≤b ∧ b≤a+2*(t+1) ∧
      2^y≤R ∧ xyrisBits (R-2^y)<xyrisBits R := by
  let c := l-((b-a-3)/2)
  have cp : 0<c := by unfold c;omega
  have cl : c≤l := Nat.sub_le _ _
  let T := R%2^c
  let y := Nat.log 2 T
  obtain ⟨_,lo,hi,lt,bd⟩ := daffodil_tail H large cp cl
  change y<c at lt
  change l-y≤max (f+1) (2*(l-c)+1) at bd
  have le : 2^y≤T := lo
  have tr : T≤R := Nat.mod_le _ _
  refine ⟨y,l-y,by omega,?_,?_,le.trans tr,?_⟩
  · unfold c at *;omega
  · unfold c at *;omega
  have tc : T<2^c := Nat.mod_lt _ (by positivity)
  have id : 2^c*(R/2^c)+T=R := Nat.div_add_mod _ _
  have eq : R-2^y=2^c*(R/2^c)+(T-2^y) := by omega
  have orig := aralia_join (R/2^c) tc
  rw [id] at orig
  rw [eq,aralia_join _ ((Nat.sub_le T (2^y)).trans_lt tc),orig]
  have eqb := aralia_bit le hi
  omega

#print axioms winter_select

end FiveSeedForest
