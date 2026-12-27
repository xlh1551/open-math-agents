import AlyssumFree
import AlyssumProduct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {B D Z b p : ℕ}

-- Charge a repeated factor once in full, and each density correction at 3/p.
def alyLoss (p b : ℕ) : ℚ :=
  (if p*p∣b then (1:ℚ)/b else 0)+(if p∣b then (3/(p:ℚ))*((1:ℚ)/b) else 0)

theorem aly_loss_nonneg (p b : ℕ) : 0≤alyLoss p b := by
  unfold alyLoss
  split_ifs <;> positivity

theorem aly_range (cover : ∀ p : ℕ, p.Prime → p≤B → p∣Z)
    (hb : b∈alyFree D Z) : b.primeFactors⊆Ioc B D := by
  intro p hp
  have ⟨pp,miss⟩ := aly_coprime hb hp
  exact mem_Ioc.mpr ⟨lt_of_not_ge (fun le => miss (cover p pp le)),
    (Nat.le_of_mem_primeFactors hp).trans (aly_free_mem hb).2.1⟩

theorem aly_pointwise (big : 4≤B) (cover : ∀ p : ℕ, p.Prime → p≤B → p∣Z)
    (hb : b∈alyFree D Z) :
    (1:ℚ)/b ≤ (if Squarefree b then alnMass b.primeFactors else 0)+
      ∑ p∈Ioc B D,alyLoss p b := by
  have sub := aly_range cover hb
  by_cases sq : Squarefree b
  · rw [if_pos sq]
    have high : ∀ p∈b.primeFactors,3<p := by
      intro p hp
      have := (mem_Ioc.mp (sub hp)).1
      omega
    apply (aly_density_loss sq high).trans
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ p∈b.primeFactors,alyLoss p b := by
        apply sum_le_sum
        intro p hp
        rw [alyLoss,if_pos (Nat.dvd_of_mem_primeFactors hp)]
        apply le_add_of_nonneg_left
        split <;> positivity
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => aly_loss_nonneg p b)
  rw [if_neg sq,zero_add]
  simp only [Nat.squarefree_iff_prime_squarefree,not_forall,not_not] at sq
  obtain ⟨p,pp,dv⟩ := sq
  have hp : p∈b.primeFactors :=
    pp.mem_primeFactors ((dvd_mul_right _ _).trans dv) (aly_free_mem hb).1.ne'
  apply le_trans _ (single_le_sum (f:=fun q => alyLoss q b)
    (fun q _ => aly_loss_nonneg q b) (sub hp))
  rw [alyLoss,if_pos dv]
  apply le_add_of_nonneg_right
  split <;> positivity

theorem aly_column (D Z : ℕ) (pp : 0<p) :
    ∑ b∈alyFree D Z,alyLoss p b ≤
      (4*((1:ℚ)/(p:ℚ)^2))*(∑ b∈alyFree D Z,(1:ℚ)/b) := by
  have once := aly_multiple (aly_closed D Z) pp
  have twice := aly_multiple (aly_closed D Z) (Nat.mul_pos pp pp)
  unfold alyLoss
  rw [sum_add_distrib,←sum_filter,←sum_filter,←mul_sum]
  apply (add_le_add twice (mul_le_mul_of_nonneg_left once
    (show 0≤(3:ℚ)/p by positivity))).trans_eq
  rw [Nat.cast_mul,←mul_assoc (3/(p:ℚ)),div_mul_div_comm,←pow_two]
  ring

#print axioms aly_loss_nonneg
#print axioms aly_range
#print axioms aly_pointwise
#print axioms aly_column

end FiveSeedForest
