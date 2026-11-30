import FiveBinaryPrimePowerGrowth
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxHeartbeats 3000000

noncomputable def powerIndices (a : ℕ) : Finset ℕ :=
  a.primeFactors.biUnion (fun p => (range (a.factorization p)).image (fun j => p^(j+1)))

theorem power_indices_card (a : ℕ) :
    (powerIndices a).card=∑p∈a.primeFactors,a.factorization p := by
  classical
  let seq (p : ℕ):=(range (a.factorization p)).image (fun j => p^(j+1))
  have dis : Set.PairwiseDisjoint (↑a.primeFactors) seq := by
    intro p pm q qm pq
    apply disjoint_left.mpr
    intro d pp qq
    obtain ⟨i,_,h⟩:=mem_image.mp pp
    obtain ⟨j,_,h'⟩:=mem_image.mp qq
    have eq:=h.trans h'.symm
    have dv : p∣q^(j+1) := eq ▸ dvd_pow_self p (Nat.succ_ne_zero i)
    have ppr:=Nat.prime_of_mem_primeFactors pm
    have qpr:=Nat.prime_of_mem_primeFactors qm
    exact pq ((Nat.prime_dvd_prime_iff_eq ppr qpr).mp (ppr.dvd_of_dvd_pow dv))
  change (a.primeFactors.biUnion seq).card=_
  rw [card_biUnion dis]
  apply sum_congr rfl
  intro p pm
  have hp:=Nat.prime_of_mem_primeFactors pm
  dsimp [seq]
  rw [card_image_of_injective _ (fun i j h => by have := Nat.pow_right_injective hp.two_le h;omega),card_range]

theorem power_indices_spec {a d : ℕ} (dm : d∈powerIndices a) : d∣a ∧ IsPrimePow d := by
  classical
  obtain ⟨p,pm,dpm⟩:=mem_biUnion.mp dm
  obtain ⟨j,jm,rfl⟩:=mem_image.mp dpm
  obtain ⟨pr,_,nz⟩:=Nat.mem_primeFactors.mp pm
  have small:=mem_range.mp jm
  exact ⟨(pr.pow_dvd_iff_le_factorization nz).mpr small,⟨p,j+1,pr.prime,Nat.succ_pos _,rfl⟩⟩

/-- The number of prime factors of a counted with multiplicity admits every fixed
linear penalty in the odd valuations, at the cost of an explicit additive constant. -/
theorem multiplicity_growth {n e : ℕ} {S : Finset ℕ} (D : Data n S) :
    let a:=padicValNat 2 n
    (e+1)*(∑p∈a.primeFactors,a.factorization p)≤
      (e+1)*(5*79^e+2*(7*e+6)) + ∑s∈S,n.factorization s := by
  intro a
  rw [←power_indices_card]
  exact prime_power_multiplicity_budget D (fun _ dm => (power_indices_spec dm).1)
    (fun _ dm => (power_indices_spec dm).2)
end FiveSeedForest
#print axioms FiveSeedForest.power_indices_card
#print axioms FiveSeedForest.multiplicity_growth
