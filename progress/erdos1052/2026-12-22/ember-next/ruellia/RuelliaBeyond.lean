import RuelliaRead

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_impossible (gap : z*p+1≤P) (cap : P<z*p+4)
    (md : (Z+P+1)%15=(z*(p+1))%15) (zp : z%15=1 ∨ z%15=8)
    (good : endiveDigit (Z%15)=true) : False := by
  rw [Nat.mul_succ] at md
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at good
  omega

theorem rll_beyond (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (time : s≤m+3)
    (mn : p=jsnTop d (bayWidth d) (bayHeight d) m)
    (cz : pavC d m%15=0) (zp : 2^s%15=1 ∨ 2^s%15=8)
    (lo : (2^s*p+1)^2<(2^s)^2*2^(m+2)*q)
    (hi : (2^s)^2*2^(m+2)*q<(2^s*p+4)^2) : False := by
  obtain ⟨left,right,fit⟩ := rll_read bad H time lo hi
  have ph := (nym_data bad H).2.2
  have hj := H.main.hc
  have eq := H.band.sum
  generalize hx : 2^bayWidth d-d=D at eq
  rw [show bayWidth d=bayHeight d+(m+s)+(bayWidth d-bayHeight d-(m+s)) by omega,
    pow_add 2 (_+(m+s))] at eq
  have fl := endive_floor H.band.pos eq (by positivity)
  have top := pav_sum bad H le_rfl
  rw [←mn] at top
  have rem : 2^(bayHeight d+(m+s)) ≡ 2^s*2^(m+1) [MOD 15] := by
    rw [←pow_add]
    unfold Nat.ModEq
    rw [nerine_cycle,nerine_cycle (s+_),show (bayHeight d+(m+s))%4=(s+(m+1))%4 by omega]
  have rel : 2^(m+1) ≡ p+1 [MOD 15] := by unfold Nat.ModEq;omega
  have out := rem.trans (rel.mul_left _)
  rw [←fl,←hx,←Nat.add_assoc] at out
  exact rll_impossible left right out zp (endive_digit H.band.legal _)

#print axioms rll_impossible
#print axioms rll_beyond

end FiveSeedForest
