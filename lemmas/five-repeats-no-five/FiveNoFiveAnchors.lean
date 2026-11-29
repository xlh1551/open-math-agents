import FiveNoFiveFourForced
namespace FiveNoFive
open Finset

theorem two_sources {n b c r : ℕ} {S : Finset ℕ} (D : Data n S) (rp : r.Prime) (r2 : r≠2)
    (bm : b∈n.primeFactors) (cm : c∈n.primeFactors) (ne : b≠c) :
    value n b r+value n c r ≤ n.factorization r := by
  have sub : ({b,c}:Finset ℕ)⊆n.primeFactors := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro bm cm
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun p => value n p r) sub (fun _ _ _ => Nat.zero_le _)
  rwa [sum_pair ne,valuation_sum D rp r2] at le

def ordinary_shift (p : ℕ) := p+1

set_option maxHeartbeats 1500000 in
theorem extra_block {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pm : p∈ordinary n S) :
    ¬ ((p≠61 ∧ 31∣p+1) ∨ (n.factorization 11=2 ∧ (61∣p+1 ∨ 121∣p+1))) := by
  obtain ⟨mem,p2,ns⟩ := mem_filter.mp pm
  have ep := simple D (Nat.prime_of_mem_primeFactors mem) p2 (Nat.dvd_of_mem_primeFactors mem) ns
  obtain ⟨_,_,h43,h61⟩ := four_forced D big h13
  rintro (⟨ne,dv⟩|⟨e11,hd⟩)
  · exact ne (unique_parent_of_31 D h61 mem (by simpa only [ep,pow_one,Nat.add_comm 1] using dv))
  · have p11 : Nat.Prime 11 := by norm_num1
    have m11 : 11∈n.primeFactors := by
      apply mem_of_repeated D
      rcases D.shape with eq|eq <;> rw [eq] <;> decide
    rcases hd with dv|dv
    · apply separated D mem m11 (fun eq => ns (eq ▸ (by rcases D.shape with s|s <;> rw [s] <;> decide : 11∈S)))
        (by norm_num1 : Nat.Prime 61) (by decide) (outside_actual D (by decide))
      · simpa only [ep,pow_one,Nat.add_comm 1] using dv
      · rw [e11];decide
    · have pr43 : Nat.Prime 43 := by norm_num1
      have m43 := Nat.mem_primeFactors.mpr ⟨pr43,h43,D.perfect.2.ne'⟩
      have ne : p≠43 := by rintro rfl;exact (by decide : ¬121∣43+1) dv
      have bound := two_sources D p11 (by decide) mem m43 ne
      have e43 := simple D pr43 (by decide) h43 (outside_actual D (by decide))
      rw [e11] at bound
      have vp : 2≤value n p 11 := by
        rw [value,ep,pow_one,Nat.add_comm 1]
        exact (p11.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp dv
      have vc : 1≤value n 43 11 := by
        rw [value,e43]
        exact p11.factorization_pos_of_dvd (by norm_num1) (by decide)
      omega
end FiveNoFive
