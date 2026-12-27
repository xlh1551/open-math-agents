import AstrantiaSift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {q s a : ℕ} {U D : Finset ℕ}

theorem ast_alone (free : AstFree U) (qm : q∈U) (rangeQ : 512≤q) (small : q<32768)
    (sm : s∈U) (dv : s∣q+1) (casesS : s=13 ∨ s=127 ∨ s=1663)
    (only : ∀ r∈U,r∣q+1 → r=s) : q=1663 := by
  have cut : q+1∣2^15*(∏ r∈({s} : Finset ℕ),r) :=
    ast_extract free (singleton_subset_iff.mpr sm) (dvd_prod_of_mem (fun i : ℕ => i+1) qm)
      (fun _ m h => mem_singleton.mpr (only _ m h)) (Nat.succ_pos _) (by omega)
  rw [prod_singleton,mul_comm] at cut
  obtain ⟨t,eq⟩ := dv
  rw [eq] at cut
  have hit := Nat.dvd_of_mul_dvd_mul_left (free.spec s sm).2.1.pos cut
  obtain ⟨i,lo,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hit
  have tab : ∀ x∈({13,127,1663} : Finset ℕ),∀ i∈range 16,
      let v := x*2^i-1
      512≤v → v<32768 → v%3=1 → v.Prime → v=1663 := by decide +kernel
  have mem : s∈({13,127,1663} : Finset ℕ) := by simpa only [mem_insert,mem_singleton] using casesS
  have h := tab s mem i (mem_range.mpr (by omega))
  dsimp only at h
  rw [←hi,←eq,Nat.add_sub_cancel] at h
  exact h rangeQ small (free.spec q qm).2.2 (free.spec q qm).2.1

-- Below 32768 a leaf touching just one of the three possible heads
-- must be 1663. The other short leaves must touch both available heads.
theorem ast_both (free : AstFree U) (qm : q∈U) (lo : 512≤q) (ne : q≠1663)
    (sm : s∈U) (dv : s∣q+1) (which : a=13 ∨ a=1663)
    (allowed : ∀ r∈U,r∣q+1 → r=a ∨ r=127) :
    32768≤q ∨ (a∣q+1 ∧ 127∣q+1 ∧ 2*a*127≤q+1) := by
  by_cases small : q<32768
  · have opt : s=13 ∨ s=127 ∨ s=1663 := by have := allowed s sm dv;omega
    have other : ¬∀ r∈U,r∣q+1 → r=s := fun h => ne (ast_alone free qm lo small sm dv opt h)
    push Not at other
    obtain ⟨r,rm,rd,diff⟩ := other
    have sd := allowed s sm dv
    have ad := allowed r rm rd
    have pair : a∣q+1 ∧ 127∣q+1 := by
      rcases sd with h|h <;> rcases ad with g|g <;> rw [h] at dv <;> rw [g] at rd <;> omega
    have co : Nat.Coprime (2*a) 127 := by rcases which with rfl|rfl <;> decide
    have co2 : Nat.Coprime 2 a := by rcases which with rfl|rfl <;> decide
    have even := even_iff_two_dvd.mp ((free.spec q qm).2.1.odd_of_ne_two (by omega)).add_one
    have hit := co.mul_dvd_of_dvd_of_dvd (co2.mul_dvd_of_dvd_of_dvd even pair.1) pair.2
    exact Or.inr ⟨pair.1,pair.2,Nat.le_of_dvd (Nat.succ_pos _) hit⟩
  exact Or.inl (by omega)

theorem ast_pure_high (free : AstFree U) (low : ∀ q∈U \ D,512≤q) :
    ∀ q∈astPure U (U \ D),2^11≤q := by
  intro q m
  obtain ⟨t,no⟩ := mem_filter.mp m
  have qm := (mem_filter.mp t).1
  obtain ⟨v,_,odd,eq⟩ := ast_terminal free sdiff_subset t (fun s sm h => (no s sm h).elim)
  have lo := low q qm
  have v9 : 9<v :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show (2:ℕ)^9<2^v by omega)
  have ov := Nat.odd_iff.mp odd
  have vn : v≠11 := by
    intro same
    rw [same] at eq
    have qp := (free.spec q (mem_sdiff.mp qm).1).2.1
    rw [show q=2047 by omega] at qp
    exact (by decide : ¬Nat.Prime 2047) qp
  have h := Nat.pow_lt_pow_right (by decide : 1<2) (show 11<v by omega)
  omega

#print axioms ast_alone
#print axioms ast_both
#print axioms ast_pure_high

end FiveSeedForest
