import TamariskScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem tamarisk_factor (lt : A<d) (md : d ≡ A [MOD 2^w]) :
    ∃ n X, w≤n ∧ Odd X ∧ d=A+2^n*X := by
  obtain ⟨n,X,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.sub_pos_of_lt lt).ne'
  have dv := (Nat.modEq_iff_dvd' lt.le).mp md.symm
  have le : w≤n := by
    by_contra! lo
    have hit := (pow_dvd_pow 2 (show n+1≤w by omega)).trans dv
    rw [eq,pow_succ] at hit
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^n) hit
    have := Nat.odd_iff.mp odd
    omega
  exact ⟨n,X,le,odd,by omega⟩

theorem tamarisk_tail (legal : Ivy (d-1)) (dp : 0<d) (eq : d+L=2^u*Y)
    (small : L<2^u) (oy : Odd Y) : Ivy (Y-1) := by
  have yp := oy.pos
  have id : d-1=2^u-1-L+2^u*(Y-1) := by
    have le := Nat.le_mul_of_pos_right (2^u) yp
    rw [Nat.mul_sub,mul_one];omega
  have cut : (d-1)/2^u=Y-1 := by
    rw [id,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by omega),zero_add]
  rw [←cut]
  exact ixora_zero legal (by rw [cut];have := Nat.odd_iff.mp oy;omega)

#print axioms tamarisk_factor
#print axioms tamarisk_tail

end FiveSeedForest
