import SedgeIdentity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

set_option maxHeartbeats 4000000

/-- Numerical exclusion from a square equation and one residue. -/
theorem sedge_numeric {x : ℤ} (np : 2≤N) (len : 2*n≤N)
    (bp : 0<B) (bm : B≤M) (qp : 0<q) (qm : q≤M)
    (sq : R^2=B*T) (eq : x^2+4*B=4*q*R*(T:ℤ)^n+q^2)
    (dv : ((T+1:ℕ):ℤ)∣x+q+2*R*(T:ℤ)^n)
    (mh : 1024*M^4≤H) (nh : 16*N^4≤H)
    (hb : b≤1) (scale : 4*k=2*n+4+2*b) : T≤H^(9*k) := by
  have kp : 0<k := by omega
  have mp : 0<M := by omega
  obtain ⟨big,m2,slack,cap⟩ := sedge_slack mp mh
  rcases le_or_gt T H with le|huge
  · exact le.trans (by simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0<H) (by omega : 1≤9*k))
  have tp : 0<T := by omega
  have room := sedge_room bp bm sq mh huge
  have rp : 0<R := by omega
  let σ := (-1:ℤ)^n
  let β := (2*σ*R-q)*x
  let γ := ((q^2+4*B:ℕ):ℤ)
  obtain ⟨sgn,div,form,absEq⟩ := sedge_identity sq eq dv
  obtain ⟨z,cong,size⟩ := sedge_apply (σ:=σ) (β:=β) (γ:=γ) (r:=2*k-1)
    sgn np len bp bm qm sq rp rfl form div slack k (by omega) hb
  rw [show 2*k-1+1=2*k by omega] at size
  obtain ⟨lo,hi⟩ := sedge_root_four bp bm qp qm tp room sq absEq
  obtain ⟨lt,gt⟩ := sedge_sign (σ:=σ) sgn (show q≤R by omega)
  obtain ⟨low,high⟩ := sedge_weight bp bm sq hb lo hi lt gt scale
  have rad := (sedge_four bp bm sq).2.trans (Nat.mul_le_mul_right _ m2)
  have ap : 0<(2*γ).natAbs := by
    unfold γ
    rw [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs=2 by decide]
    positivity
  have mul : (2*γ).natAbs≤H := by
    unfold γ
    rw [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs=2 by decide]
    have := sedge_constant bp bm qm
    have := Nat.pow_le_pow_right mp (by decide : 2≤4)
    omega
  refine sedge_compare kp tp big nh rad ap mul low
    (high.trans (Nat.mul_le_mul_right _ cap)) ?_ size (sedge_alternative cong le_rfl)
  unfold β
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,mul_assoc]

#print axioms sedge_numeric

end FiveSeedForest
