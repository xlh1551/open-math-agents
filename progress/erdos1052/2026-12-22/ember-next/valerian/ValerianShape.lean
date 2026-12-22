import ValerianCollect

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

def valerianBeta (A k r : ℕ) : ℤ := 2^(r+3)*(2^r-(A:ℤ)*k)

def ValerianShape (A c k r w q : ℕ) : Prop :=
  (q:ℤ)=((c*k+3:ℕ):ℤ)+(-(2:ℤ)^(r+3))*2^w+valerianBeta A k r*(2^w)^2 ∨
  (q:ℤ)=((c*k+3:ℕ):ℤ)+(2:ℤ)^(r+3)*2^w+valerianBeta A k r*(2^w)^2

theorem valerian_shape (eq : XenonEq e u q k) (form : e+c=A*2^a)
    (range : u=a+r) (split : a=2*w+r+3) : ValerianShape A c k r w q := by
  have av : (2:ℤ)^a=2^(r+3)*(2^w)^2 := by rw [←pow_mul,←pow_add,show r+3+w*2=a by omega]
  have uv : (2:ℤ)^u=2^r*2^a := by rw [←pow_add,show r+a=u by omega]
  have vv : (2:ℤ)^((u+3)/2)=2^(r+3)*2^w := by rw [←pow_add,show r+3+w=(u+3)/2 by omega]
  have f : (e:ℤ)+c=A*(2:ℤ)^a := by exact_mod_cast form
  have ev : (e:ℤ)=A*(2:ℤ)^a-c := by omega
  unfold ValerianShape valerianBeta
  push_cast
  rcases eq with ⟨_,h⟩|⟨_,h⟩
  · left
    have t : (2:ℤ)^((u+3)/2)+q+e*(k:ℤ)=3+2^u := by exact_mod_cast h
    rw [ev,vv,uv,av] at t
    linear_combination t
  right
  have t : (q:ℤ)+e*(k:ℤ)=3+2^u+2^((u+3)/2) := by exact_mod_cast h
  rw [ev,vv,uv,av] at t
  linear_combination t

#print axioms valerian_shape

end FiveSeedForest
