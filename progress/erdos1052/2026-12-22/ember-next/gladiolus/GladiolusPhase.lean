import FoxgloveFinish

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem glad_phase (H : Sweetpea e d j h u g m q) (oh : h%2=1) :
    m%4=(u+j)%4 ∧ q%2=1 ∧ q≠2^u+1 ∧
    q ≡ 2^u*(2^(j%4)-1)^2+1 [MOD 15] := by
  have scale := H.scale
  have gr := H.grade
  have sp := H.lower.split
  have dp := H.lower.big
  have eight := H.eight
  have dm : d ≡ 1 [MOD 15] := by unfold Nat.ModEq;have := nerine_fifteen H.legal;omega
  have ev := dvd_pow_self 2 H.odd.pos.ne'
  have od : q%2=1 := by
    have eq := congrArg (· % 2) H.lower.first
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd ev,zero_mul,Nat.mul_mod d,
      show d%2=1 by omega,one_mul,Nat.mod_mod] at eq
    exact eq.symm
  have off := dill_odd H.lower.main dp H.lower.below
    (show 1≤2^u*d by have := Nat.le_mul_of_pos_left d (by positivity : 0<2^u);omega)
    (by have := dvd_mul_of_dvd_left ev d;omega)
  refine ⟨by omega,od,off,?_⟩
  have md : 2^j-d ≡ 2^(j%4)-1 [MOD 15] := by
    apply Nat.ModEq.add_right_cancel dm
    rw [Nat.sub_add_cancel H.lower.below.le,Nat.sub_add_cancel (show 1≤2^(j%4) from
      (show 0<2^(j%4) by positivity))]
    exact nerine_cycle j
  have eq := ((md.pow 2).mul_left (2^u)).add_right 1
  rw [H.lower.first] at eq
  simpa only [one_mul] using ((dm.symm.mul_right q).trans eq)

theorem glad_cycle (H : Sweetpea e d j h u g m q) (oh : h%2=1)
    (val : q=2^u+2+a) (eq : d+a=2^l*Y) (odd : Odd Y) (sm : a<2^l) :
    j%4=2 ∧ l%4=(m+1)%4 := by
  have tail := tamarisk_tail H.legal H.lower.big.le eq sm odd
  have ym : Y ≡ 1 [MOD 15] := by
    unfold Nat.ModEq;have := odd.pos;have := nerine_fifteen tail;omega
  have y := ym.mul_left (2^l)
  rw [mul_one,←eq] at y
  obtain ⟨phase,_,_,md⟩ := glad_phase H oh
  have dm := nerine_fifteen H.legal
  have dp := H.lower.big
  have cmp : 2^u+2^l ≡ 2^u*(2^(j%4)-1)^2 [MOD 15] := by
    apply Nat.ModEq.add_right_cancel' 1
    apply Nat.ModEq.trans _ md
    unfold Nat.ModEq at y ⊢
    omega
  have cu : 2^u ≡ 2^(u%4) [MOD 15] := nerine_cycle u
  have cl : 2^l ≡ 2^(l%4) [MOD 15] := nerine_cycle l
  have hit := (cu.symm.add cl.symm).trans (cmp.trans (cu.mul_right _))
  have table : ∀ r s t : Fin 4, 2^r.val+2^s.val ≡ 2^r.val*(2^t.val-1)^2 [MOD 15] →
      t.val=2 ∧ s.val=(r.val+3)%4 := by decide +kernel
  have aux := table ⟨u%4,by omega⟩ ⟨l%4,by omega⟩ ⟨j%4,by omega⟩ hit
  dsimp only at aux
  omega

#print axioms glad_phase
#print axioms glad_cycle

end FiveSeedForest
