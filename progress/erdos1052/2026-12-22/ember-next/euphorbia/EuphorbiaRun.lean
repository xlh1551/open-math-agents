import EuphorbiaMultiple

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem euphorbia_exact (md : x ≡ 2^L [MOD 2^(L+1)]) :
    ∃ b, x=2^L*(2*b+1) := by
  have eq : x%2^(L+1)=2^L :=
    (show x%2^(L+1)=2^L%2^(L+1) from md).trans
      (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have id := Nat.mod_add_div x (2^(L+1))
  rw [eq] at id
  generalize x/2^(L+1)=b at id
  rw [pow_succ] at id
  exact ⟨b,by rw [←id];ring⟩

theorem euphorbia_odd_run (ix : Ivy D) (ap : 1≤a) (al : a<L) (ar : a%4=0)
    (lr : L%4=1) (hp : 0<H) (hs : 2*H<2^a)
    (md : D+1+2^a+2^L ≡ H [MOD 2^(L+1)]) : False := by
  let F := 2^a+1-H
  have val : D+F ≡ 2^L [MOD 2^(L+1)] := by
    apply Nat.ModEq.add_right_cancel' (H+2^L)
    have pw : 2^L+(H+2^L)=H+2^(L+1) := by rw [pow_succ];omega
    rw [pw,show D+F+(H+2^L)=D+1+2^a+2^L by unfold F;omega]
    exact md.trans (by simpa only [add_zero] using
      (dvd_refl (2^(L+1))).zero_modEq_nat.add_left H)
  obtain ⟨b,eq⟩ := euphorbia_exact val
  have pw : 2^a=2^(a-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel ap]
  have := aconite_run ix (by omega : a-1<L) (by unfold F;omega : 2^(a-1)<F)
    (by unfold F;omega) eq
  omega

#print axioms euphorbia_exact
#print axioms euphorbia_odd_run

end FiveSeedForest
