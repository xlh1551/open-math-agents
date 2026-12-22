import BerberisBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem berberis_cumulative (G : Finset ℕ) (high : 252≤Nat.log 2 N) :
    (Nat.log 2 N)^3*(asterSet 1 N G).card^2 ≤ 2^26*N^2*G.card := by
  have nz : N≠0 := by intro eq; simp [eq] at high
  let H := G.filter (· ≤ Nat.log 2 N)
  have sub : asterSet 1 N G ⊆ asterSet 1 N H := by
    intro e he
    obtain ⟨mem,g,hg,hit⟩ := mem_filter.mp he
    have top := (mem_Ico.mp mem).2
    have le := Nat.log_mono_right (b:=2) (show e≤N by omega)
    have gap := (aster_gap hit).2.2.2.2.1
    exact mem_filter.mpr ⟨mem,g,mem_filter.mpr ⟨hg,by omega⟩,hit⟩
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card sub) 2)).trans
  apply (berberis_slice 1 high (Nat.pow_log_le_self 2 nz)
    (G:=H) (fun _ h => (mem_filter.mp h).2)).trans
  exact Nat.mul_le_mul_left _ (card_filter_le _ _)

theorem berberis_relative (G : Finset ℕ) (high : 252≤Nat.log 2 N) :
    Nat.log 2 N*(asterSet 1 N G).card^2 ≤ 2^30*G.card*(anisePi N)^2 := by
  let t := Nat.log 2 N
  have nz : N≠0 := by intro eq; simp [eq] at high
  have tp : 0<t := by unfold t; omega
  have pi := anise_pi (by omega : 2≤Nat.log 2 N) (Nat.pow_log_le_self 2 nz)
    (Nat.lt_pow_succ_log_self (by decide) N)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<t^2)
  calc
    _ = t^3*(asterSet 1 N G).card^2 := by unfold t;ring
    _ ≤ 2^26*N^2*G.card := berberis_cumulative G high
    _ ≤ 2^26*(3*t*anisePi N)^2*G.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pi 2))
    _ = (2^26*9)*(t^2*G.card*anisePi N^2) := by ring
    _ ≤ 2^30*(t^2*G.card*anisePi N^2) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

#print axioms berberis_cumulative
#print axioms berberis_relative

end FiveSeedForest
