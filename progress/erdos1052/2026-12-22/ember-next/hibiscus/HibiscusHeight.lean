import HibiscusFinite

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem hibiscus_height (ap : 2≤a) (ha : h≤a+1) (ht : 4*h≤2*a+u+1)
    (bad : (4*a+u)*(2*a+u+4-4*h)≤u^2)
    (old : u^2<(4*a+u)*(2*a+u+4-4*h+2)) :
    u≤4*a ∧ 2*(a+1-h)*(4*a+u)+a*u≤4*a^2 ∧ hibiscusH a u=h := by
  let V := 4*a+u
  let S := a+1-h
  have vpos : 0<V := by unfold V;omega
  have g : (2*a+u+4-4*h)+4*h=2*a+u+4 := by omega
  have s : S+h=a+1 := by unfold S;omega
  have lim : 2*S*V+a*u≤4*a^2 := by
    unfold V
    nlinarith only [bad,congrArg (fun w => w*(4*a+u)) g,congrArg (fun w => w*(4*a+u)) s]
  have top : u≤4*a := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<a)
    nlinarith only [lim,Nat.zero_le (2*S*V)]
  refine ⟨top,lim,?_⟩
  have sub : a*(4*a-u)+a*u=a*(4*a) := by rw [←mul_add,Nat.sub_add_cancel top]
  have lower : S≤a*(4*a-u)/(2*V) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    nlinarith only [lim,sub]
  have upper : a*(4*a-u)/(2*V)<S+1 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    unfold V
    nlinarith only [old,sub,congrArg (fun w => w*(4*a+u)) g,
      congrArg (fun w => w*(4*a+u)) s,ap,Nat.zero_le u]
  unfold hibiscusH
  change a+1-a*(4*a-u)/(2*V)=h
  omega

#print axioms hibiscus_height

end FiveSeedForest
