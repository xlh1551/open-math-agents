import OreganoCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

set_option maxHeartbeats 4000000

theorem oregano_numeric {x : ℤ} (np : 2≤N) (len : 2*n≤N)
    (bp : 0<B) (bm : B≤W^2) (qp : 0<q) (qm : q≤W)
    (sq : R^2=B*T) (eq : x^2+4*B=4*q*R*(T:ℤ)^n+q^2)
    (dv : ((T+1:ℕ):ℤ)∣x+q+2*R*(T:ℤ)^n)
    (mh : 64*W^2≤H) (nh : (16*N^4)^2≤H)
    (hb : b≤1) (scale : 4*k=2*n+4+2*b) (kp : 7≤k) : T≤H^(9*k) := by
  by_contra! huge
  have wp : 0<W := by omega
  have big : 16≤H := by omega
  have tp : 0<T := by omega
  have room := oregano_room wp bp sq mh kp huge
  have rp : 0<R := by omega
  have qm2 : q≤W^2 := qm.trans (by rw [pow_two];exact Nat.le_mul_of_pos_right _ wp)
  let σ := (-1:ℤ)^n
  let β := (2*σ*R-q)*x
  let γ := ((q^2+4*B:ℕ):ℤ)
  obtain ⟨sgn,div,form,absEq⟩ := sedge_identity sq eq dv
  obtain ⟨z,cong,size⟩ := oregano_apply (σ:=σ) (β:=β) (γ:=γ) (r:=2*k-1)
    sgn np len bp bm qm sq rp rfl form div mh k (by omega) hb
  rw [show 2*k-1+1=2*k by omega] at size
  obtain ⟨lo,hi⟩ := sedge_root_four bp bm qp qm2 tp room sq absEq
  obtain ⟨lt,gt⟩ := sedge_sign (σ:=σ) sgn (show q≤R by omega)
  obtain ⟨low,high⟩ := sedge_weight bp bm sq hb lo hi lt gt scale
  have rad := (sedge_four bp bm sq).2.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by omega : W^2≤H) 2))
  have two : (2*W)^4≤H^2 := by
    rw [show (2*W)^4=(4*W^2)^2 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  have cap : 2025*(W^2)^7≤H^7 := by
    apply le_trans _ (Nat.pow_le_pow_left mh 7)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have ap : 0<(2*γ).natAbs := by
    unfold γ
    rw [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs=2 by decide]
    positivity
  have mul : (2*γ).natAbs≤H := by
    unfold γ
    rw [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs=2 by decide]
    have := oregano_constant bm qm
    omega
  apply huge.not_ge
  refine oregano_compare kp tp big nh rad two ap mul low
    (high.trans (Nat.mul_le_mul_right _ cap)) ?_ size (sedge_alternative cong le_rfl)
  unfold β
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,mul_assoc]

#print axioms oregano_numeric

end FiveSeedForest
