import AgeratumBridge
import AgeratumOffsets
import AgeratumCRT

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C D t x s : ℕ} {T : Finset ℕ}

theorem agr_product (xx : x=2^(2*t)) (size : t*s≤x) :
    primorial x*(x^2)^s≤2^(6*x) := by
  have eq : (x^2)^s=2^(4*(t*s)) := by
    rw [xx,←pow_mul,←pow_mul]
    congr 1
    ring
  calc
    _ ≤ 4^x*(x^2)^s := Nat.mul_le_mul_right _ (primorial_le_four_pow x)
    _ = 2^(2*x+4*(t*s)) := by rw [eq,pow_add,pow_mul (2:ℕ) 2 x]; norm_num
    _ ≤ 2^(6*x) := Nat.pow_le_pow_right (by decide) (by omega)

theorem agr_gap (cp : 0<C) (tp : 0<t) (xx : x=2^(2*t))
    (cut : D=2^(16*C*C.factorial)) (cd : C≤D) (dx : D≤x)
    (smooth : 2*t*D.factorial*C*2^t≤x)
    (upper : t*((Ioc x (C*x)).filter Nat.Prime).card≤C*x)
    (count : x/t≤T.card)
    (fresh : ∀p∈T,p.Prime ∧ x<p ∧ p≤x^2) :
    ∃ A : ℕ, x^2<A ∧ A≤x^2+2^(6*x) ∧ ∀n∈Icc 1 (C*x), ¬(A+n).Prime := by
  obtain ⟨z,U,small,covered⟩ := agr_spares cp tp xx cut cd dx smooth upper
  obtain ⟨A,above,bound,matchRes,assigned⟩ :=
    agr_crt (agrResidue D z) (small.trans count) fresh
  have size : t*U.card≤x := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le tp).mp small
  have prod := agr_product xx size
  refine ⟨A,above,by omega,?_⟩
  intro n hn
  by_cases mem : n∈U
  · exact assigned n mem
  exact agr_block above matchRes (covered n hn mem)

#print axioms agr_product
#print axioms agr_gap

end FiveSeedForest
