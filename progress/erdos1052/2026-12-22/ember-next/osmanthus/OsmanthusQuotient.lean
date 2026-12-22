import OsmanthusOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ}

theorem osmanthus_growth (lp : 0<l) (tp : 1<T) :
    (2^l-1)*T<2^(l*T)-1 := by
  have high := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  induction T, tp using Nat.le_induction with
  | base =>
    rw [pow_mul]
    change (2^l-1)*2<(2^l)^2-1
    have sq := Nat.pow_le_pow_left (show 1≤2^l-1 by omega) 2
    have diff : 2^l=(2^l-1)+1 := by omega
    have val : (2^l)^2=(2^l-1)^2+2*(2^l-1)+1 := by
      calc
        _ = ((2^l-1)+1)^2 := congrArg (·^2) diff
        _ = _ := by ring
    omega
  | succ T h ih =>
    rw [Nat.mul_succ l,pow_add,Nat.mul_succ]
    have hi := one_lt_pow₀ (by decide : (1:ℕ)<2) (show l*T≠0 by
      have : 0<T := by omega
      positivity)
    have inc := Nat.mul_le_mul_right (2^l-1) (show 1≤2^(l*T) by omega)
    rw [one_mul,Nat.mul_sub,Nat.mul_one] at inc
    omega

theorem osmanthus_quotient (odd : Odd Q) (lp : 0<l) (base : Q∣2^l-1)
    (div : D∣Q^n) (shape : D=G*T) (gp : 0<G) (tp : 1<T)
    (eq : 2^l-1=G*H) (cop : T.Coprime H) (pp : p.Prime) (hit : p∣T) :
    ∃ F : ℕ, D*F+1=2^(l*T) ∧ ¬p∣F ∧ 1<F := by
  let _ : Fact p.Prime := ⟨pp⟩
  have pos : 0<T := by omega
  obtain ⟨F,link⟩ := (osmanthus_order odd lp base div shape gp pos eq cop pos).mpr (dvd_refl T)
  have hi := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  have le : G≤2^l-1 := Nat.le_of_dvd (by omega) ⟨H,eq⟩
  have gt : D<2^(l*T)-1 := by
    rw [shape]
    exact (Nat.mul_le_mul_right _ le).trans_lt (osmanthus_growth lp tp)
  have fp : 1<F := by
    by_contra! h
    have small := Nat.mul_le_mul_left D h
    omega
  refine ⟨F,by omega,?_,fp⟩
  have src : D≠0 := by rw [shape];positivity
  have v := osmanthus_val odd lp base div shape eq cop pp hit pos
  rw [link,padicValNat.mul src (show F≠0 by omega),shape,
    padicValNat.mul gp.ne' pos.ne'] at v
  intro pd
  have := one_le_padicValNat_of_dvd (show F≠0 by omega) pd
  omega

#print axioms osmanthus_growth
#print axioms osmanthus_quotient

end FiveSeedForest
