import SedgeSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_identity {x : ℤ} (sq : R^2=B*T)
    (eq : x^2+4*B=4*q*R*(T:ℤ)^n+q^2)
    (dv : ((T+1:ℕ):ℤ)∣x+q+2*R*(T:ℤ)^n) :
    let σ := (-1:ℤ)^n
    let β := (2*σ*R-q)*x
    let γ := ((q^2+4*B:ℕ):ℤ)
    σ.natAbs=1 ∧ ((T+1:ℕ):ℤ)∣β-γ ∧
      β^2=(2*σ*R-q)^2*((q:ℤ)^2-4*B+4*q*R*(T:ℤ)^n) ∧
      x.natAbs^2+4*B=4*q*R*T^n+q^2 := by
  intro σ β γ
  have sg : σ^2=1 := by
    unfold σ
    rw [←pow_mul,mul_comm n,pow_mul,show (-1:ℤ)^2=1 by decide,one_pow]
  refine ⟨?_,sedge_div sg sq (sedge_residue dv),?_,?_⟩
  · unfold σ;rw [Int.natAbs_pow,show (-1:ℤ).natAbs=1 by decide,one_pow]
  · unfold β
    rw [mul_pow,show x^2=(q:ℤ)^2-4*B+4*q*R*(T:ℤ)^n by omega]
  have same : ((x.natAbs:ℤ))^2=x^2 := by
    rcases le_or_gt 0 x with pos|neg
    · rw [Int.natCast_natAbs,abs_of_nonneg pos]
    rw [Int.natCast_natAbs,abs_of_neg neg,neg_sq]
  rw [←same] at eq
  exact_mod_cast eq

theorem sedge_room (bp : 0<B) (bm : B≤M) (sq : R^2=B*T)
    (mh : 1024*M^4≤H) (huge : H<T) : 4*M≤R := by
  have mp : 0<M := by omega
  have le := Nat.pow_le_pow_right mp (by decide : 2≤4)
  have lt : (4*M)^2≤R^2 := by
    rw [mul_pow,sq]
    exact le_trans (by omega : 4^2*M^2≤T) (Nat.le_mul_of_pos_left _ bp)
  by_contra! no
  exact lt.not_gt (Nat.pow_lt_pow_left no (by decide))

#print axioms sedge_identity
#print axioms sedge_room

end FiveSeedForest
