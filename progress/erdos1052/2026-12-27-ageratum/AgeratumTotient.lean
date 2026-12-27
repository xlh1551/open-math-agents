import AgeratumPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {D Q a b d k : ℕ}

-- A multiple of a complete period contains at most a copies of the units.
theorem agr_periods (a b : ℕ) :
    ((Ico 0 (a*b)).filter b.Coprime).card≤a*b.totient := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    have sub : Ico 0 (a*b+b) ⊆ Ico 0 (a*b) ∪ Ico (a*b) (a*b+b) :=
      Ico_subset_Ico_union_Ico
    refine (card_le_card (filter_subset_filter b.Coprime sub)).trans ?_
    rw [filter_union]
    exact (card_union_le _ _).trans
      (Nat.add_le_add ih (Nat.filter_coprime_Ico_eq_totient b (a*b)).le)

theorem agr_totient_div (dv : d∣Q) : Q.totient≤d*(Q/d).totient := by
  have cmp : Q.totient≤((Ico 0 Q).filter (Q/d).Coprime).card := by
    rw [Nat.totient_eq_card_coprime,Nat.Ico_zero_eq_range]
    apply card_le_card
    intro i hi
    obtain ⟨mem,co⟩ := mem_filter.mp hi
    have dd : Q/d∣Q := ⟨d,(Nat.div_mul_cancel dv).symm⟩
    exact mem_filter.mpr ⟨mem,co.of_dvd_left dd⟩
  have per := agr_periods d (Q/d)
  rw [Nat.mul_div_cancel' dv] at per
  exact cmp.trans per

-- Each dyadic block gives one more copy of the totient after doubling.
theorem agr_dyadic (a : ℕ) (ap : 0<a) (dv : ∀d∈Ioc a (a*2), d∣Q) :
    Q.totient≤2*∑d∈Ioc a (a*2), (Q/d).totient := by
  apply Nat.le_of_mul_le_mul_left _ ap
  calc
    _ = ∑_d∈Ioc a (a*2), Q.totient := by
      rw [sum_const,smul_eq_mul,Nat.card_Ioc,show a*2-a=a by omega]
    _ ≤ ∑d∈Ioc a (a*2), a*2*(Q/d).totient := by
      refine sum_le_sum fun d hd => (agr_totient_div (dv d hd)).trans ?_
      exact Nat.mul_le_mul_right _ (mem_Ioc.mp hd).2
    _ = _ := by rw [←mul_sum,mul_assoc]

theorem agr_mass (k : ℕ) (dv : ∀d∈Ioc 0 (2^k), d∣Q) :
    k*Q.totient≤2*∑d∈Ioc 0 (2^k), (Q/d).totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at dv ⊢
    have left := ih (fun d hd => dv d (by
      obtain ⟨a,b⟩ := mem_Ioc.mp hd
      exact mem_Ioc.mpr ⟨a,by omega⟩))
    have right := agr_dyadic (Q:=Q) (2^k) (by positivity) (fun d hd => dv d (by
      obtain ⟨a,b⟩ := mem_Ioc.mp hd
      exact mem_Ioc.mpr ⟨by omega,b⟩))
    rw [←sum_Ioc_consecutive _ (Nat.zero_le (2^k)) (by omega : 2^k≤2^k*2),
      Nat.succ_mul,mul_add]
    exact Nat.add_le_add left right

theorem agr_factorial_mass (shape : D=2^k) :
    k*D.factorial.totient≤2*D.factorial := by
  have dv (d : ℕ) (hd : d∈Ioc 0 (2^k)) : d∣D.factorial := by
    obtain ⟨a,b⟩ := mem_Ioc.mp hd
    exact Nat.dvd_factorial a (by omega)
  have sub : Ioc 0 (2^k) ⊆ D.factorial.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨dv _ hd,(Nat.factorial_pos _).ne'⟩
  apply (agr_mass k dv).trans
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ d∈D.factorial.divisors, (D.factorial/d).totient :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [Nat.sum_div_divisors,Nat.sum_totient]

#print axioms agr_periods
#print axioms agr_totient_div
#print axioms agr_dyadic
#print axioms agr_mass
#print axioms agr_factorial_mass

end FiveSeedForest
