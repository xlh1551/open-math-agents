import GalanthusPrecision

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem helio_multiple (vp : 4≤v) (vr : v%4=0) (lr : L%4≠0) :
    ∃ a, a%4=0 ∧ a<L ∧ L<a+v ∧
    ((v≤a ∧ ∃ H, 2^a+1=(1+2^v)*H) ∨ (∃ c H, a=v*(2*c) ∧ 2^a=1+(1+2^v)*H)) := by
  let n := L/v
  let a := v*n
  have eq : a+L%v=L := Nat.div_add_mod _ _
  have rem := Nat.mod_lt L (show 0<v by omega)
  have ar : a%4=0 := by unfold a;rw [Nat.mul_mod,vr,zero_mul];rfl
  have top : a<L := by omega
  refine ⟨a,ar,top,by omega,?_⟩
  let V := 2^v
  have gp : V^2 ≡ 1 [MOD 1+V] := by
    apply Nat.ModEq.add_right_cancel' V
    have dv : 1+V∣V^2+V := by rw [sq,←mul_add_one,add_comm V 1];exact dvd_mul_left _ _
    exact dv.modEq_zero_nat.trans (dvd_refl _).zero_modEq_nat
  have pair := gp.pow (n/2)
  rw [one_pow,←pow_mul] at pair
  have av : 2^a=V^n := by unfold V a;rw [pow_mul]
  rcases (by omega : n=2*(n/2)+1 ∨ n=2*(n/2)) with odd|even
  · left
    refine ⟨Nat.le_mul_of_pos_right _ (by omega : 1≤n),?_⟩
    have md := (pair.mul_right V).add_left 1
    rw [one_mul,←pow_succ,←odd,←av,add_comm 1 (2^a)] at md
    exact (md.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  right
  rw [←even,←av] at pair
  obtain ⟨H,eq⟩ := pair.symm.dvd'
  have pos : 0<2^a := by positivity
  exact ⟨n/2,H,congrArg (v*·) even,by change 2^a-1=(1+2^v)*H at eq;omega⟩

#print axioms helio_multiple

end FiveSeedForest
