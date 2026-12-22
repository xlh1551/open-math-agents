import TulipCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tulip_lower (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y) (S : TulipScale u g m p n v l a b c r)
    (size : A≤2^p) (large : 1<A) (short : 2*p<3*l)
    (dv : 2^l∣A-1) (eq : d-1=2^l*y) (oy : Odd y) :
    ∃ z t, z<2^a ∧ t<2^c ∧ Odd t ∧ 2^(3*l)*t ≡ 2^u [MOD 15] ∧ 2^l≤t+z^3 := by
  obtain ⟨R,t,ar,rq,_,lt⟩ := tulip_base H T S size large short dv
  obtain ⟨B,db,ev,legal⟩ := tulip_block H T S size large short
  obtain ⟨z,az,oz,fz,zt⟩ := tulip_residue T S size large dv db eq oy
  rw [mul_comm 3 l,pow_mul] at db rq
  have md := tulip_fifteen H T large ar rq
  have hit := tulip_align (by positivity : 0<2^l) az db rq ar (tulip_first H S.cut)
  have xe : 2∣2^l := dvd_pow_self _ (by have := S.lp;omega)
  obtain ⟨ot,step⟩ := tulip_shift ev xe oz (tulip_q H S.cut az db) hit
  exact ⟨z,t,zt,lt,ot,md,tulip_isolate legal H.odd fz step md⟩

#print axioms tulip_lower

end FiveSeedForest
