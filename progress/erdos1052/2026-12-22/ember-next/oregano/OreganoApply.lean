import OreganoLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {W I : ℕ} {α β γ δ : ℤ}

theorem oregano_apply {σ : ℤ} (sgn : σ.natAbs=1) (np : 2≤N) (len : 2*n≤N)
    (bp : 0<B) (bm : B≤W^2) (qm : q≤W) (sq : R^2=B*T) (rp : 0<R)
    (c : γ=((q^2+4*B:ℕ):ℤ))
    (form : β^2=(2*σ*R-q)^2*((q:ℤ)^2-4*B+4*q*R*(T:ℤ)^n))
    (div : ((T+1:ℕ):ℤ)∣β-γ) (mh : 64*W^2≤H) (k : ℕ) (prec : 2*k≤r+1) (hb : b≤1) :
    ∃ z : ℤ, (2*γ)^r*β*(R:ℤ)^b ≡ z [ZMOD ((T+1:ℕ):ℤ)^k] ∧
      z.natAbs ≤ 2*W*H^(r+1)*(N^(k-1)*R*(T+1)^(k-1)) := by
  have low : γ.natAbs≤5*W^2 := by rw [c,Int.natAbs_natCast];exact oregano_constant bm qm
  have factor : (2*γ).natAbs≤64*W^2 := by
    rw [Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide]
    omega
  have step : ∀ {x : ℤ} {h : ℕ}, OreganoBox (T+1) R N k W x h →
      OreganoBox (T+1) R N k W ((β^2-γ^2)*x) ((32*W^2)^2*h) := by
    intro x h box
    apply oregano_mono (oregano_cost sgn np len bm qm sq c form box)
    apply Nat.mul_le_mul_right
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  have got := oregano_lift (oregano_one rp np bp bm sq) step rfl div factor
    (by omega) (by omega) prec
  have up := oregano_mono got (Nat.pow_le_pow_left mh _)
  simpa only [pow_zero,mul_one,one_mul] using up.1 0 b hb

#print axioms oregano_apply

end FiveSeedForest
