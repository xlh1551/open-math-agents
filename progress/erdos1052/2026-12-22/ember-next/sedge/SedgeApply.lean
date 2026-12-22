import SedgeCost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ δ : ℤ}

theorem sedge_apply {σ : ℤ} (sgn : σ.natAbs=1) (np : 2≤N) (len : 2*n≤N)
    (bp : 0<B) (bm : B≤M) (qm : q≤M) (sq : R^2=B*T) (rp : 0<R)
    (c : γ=((q^2+4*B:ℕ):ℤ))
    (form : β^2=(2*σ*R-q)^2*((q:ℤ)^2-4*B+4*q*R*(T:ℤ)^n))
    (div : ((T+1:ℕ):ℤ)∣β-γ) (slack : 550*M^4+1≤H) (k : ℕ) (prec : 2*k≤r+1) (hb : b≤1) :
    ∃ z : ℤ, (2*γ)^r*β*(R:ℤ)^b ≡ z [ZMOD ((T+1:ℕ):ℤ)^k] ∧
      z.natAbs ≤ H^(r+1)*(N^(k-1)*R*(T+1)^(k-1)) := by
  have mp : 0<M := by omega
  have le : M^2≤M^4 := Nat.pow_le_pow_right mp (by decide)
  have low : γ.natAbs≤5*M^2 := by rw [c,Int.natAbs_natCast];exact sedge_constant bp bm qm
  have factor : (2*γ).natAbs≤H := by
    rw [Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide]
    omega
  have step : ∀ {x : ℤ} {h : ℕ}, SedgeBox (T+1) R N k x h →
      SedgeBox (T+1) R N k ((β^2-γ^2)*x) (550*M^4*h) :=
    fun box => sedge_cost sgn np len bp bm qm sq c form box
  have got := sedge_lift rp (by omega) (Nat.succ_pos _) step rfl div factor (by omega) slack prec
  simpa only [pow_zero,mul_one,one_mul] using got 0 b hb

#print axioms sedge_apply

end FiveSeedForest
