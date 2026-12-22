import ImpatiensTop

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ImpBound (e d k l b : ℕ) : Prop :=
  let j := bayWidth d
  let s := Nat.log 2 e
  let u := e-2*j
  let g := e+4-4*bayHeight d
  (2*j≤e → s+l+1≤max (max (2*u) (4*k+2)) (u+g)) ∧
  (e<2*j → s+b+9≤2*g+4*k)

abbrev ImpMargins (c F G l b : ℕ) : Prop :=
  Odd c ∧ c∣120 ∧ 4*F^2*2^l≤(8*c)^2 ∧ 4*G^2*2^b≤(64*c)^2 ∧
    4*2^l≤(8*c)^2 ∧ 4*2^b≤(8*c)^2

variable {R : ℤ}

theorem imp_transfer (bad : PoppyBad e d) (op : Odd p) (dp : p∣e)
    (base : 2^Nat.log 2 e<4*p^2) (kp : 1≤k)
    (res : (2:ℤ)^(e/2) ≡ R [ZMOD ↑(c*p)]) (sig : ImpSign k R F G)
    (margins : ImpMargins c F G l b) : ImpBound e d k l b := by
  obtain ⟨oc,dc,lf,hg,lq,hq⟩ := margins
  obtain ⟨dyad,even,fp,gp⟩ := imp_dyad sig kp
  have odd := oc.mul op
  have div : c*p∣120*e := mul_dvd_mul dc dp
  unfold ImpBound
  dsimp only
  constructor
  · intro lower
    obtain ⟨m,q,H⟩ := sweetpea_data bad lower
    obtain ⟨t,time⟩ := H.odd
    rcases imp_lower bad H time odd div res even (haw_lower_power bad H time dyad) with gap|gap
    · exact le_max_of_le_right (imp_actual base lq gap H.upper H.scale)
    have le := imp_jump base fp lf (imp_low_estimate sig time gap)
    omega
  intro upper
  obtain ⟨f,x,m,q,H,_⟩ := eust_data bad upper (R:=(2:ℤ)^(e/2)) (Int.ModEq.refl _)
  have sc := (fox_band bad upper H).2
  have width : 4*bayHeight d+2*bayWidth d≤2*e := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    exact (endive_width D free fail upper).1
  rcases imp_upper bad upper H odd div res even (haw_upper_power bad upper H dyad) with gap|gap
  · have le := imp_actual base hq gap H.top sc
    omega
  have le := imp_jump base gp hg (imp_high_estimate sig kp H.time gap)
  omega

#print axioms imp_transfer

end FiveSeedForest
