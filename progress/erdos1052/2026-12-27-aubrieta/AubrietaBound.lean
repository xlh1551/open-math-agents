import AubrietaCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p b : ℕ} {S T : Finset ℕ}

theorem aub_small (T : Finset ℕ) (b : ℕ) : aubSmall T b⊆T := filter_subset _ _

theorem aub_floor (T : Finset ℕ) (b : ℕ) :
    ∀ q∈T \ aubSmall T b,2^b≤q := by
  intro q h
  obtain ⟨qm,abs⟩ := mem_sdiff.mp h
  exact le_of_not_gt (fun lt => abs (mem_filter.mpr ⟨qm,lt⟩))

theorem aub_bound (m : T∈ascCandidates S p) (_big : 3≤b) (odd : Odd b) :
    let D := aubSmall T b
    1-aubLoss S T D b≤arnRatio (T \ D) ∧ arnRatio (T \ D)≤1 :=
  ⟨aub_tail m (aub_small T b) odd (aub_floor T b),arn_upper _⟩

theorem aub_coprime (m : T∈ascCandidates S p) (b : ℕ) :
    let D := aubSmall T b
    Nat.Coprime (shiftProduct D) (∏ q∈T \ D,q) := by
  intro D
  have sub : D⊆T := aub_small T b
  have co : Nat.Coprime (shiftProduct D) (∏ q∈T \ D,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q h
    have lo := aub_floor T b q h
    obtain ⟨qb,qp,_⟩ := aub_spec m (mem_sdiff.mp h).1
    apply Nat.Coprime.symm
    apply qp.coprime_iff_not_dvd.mpr
    intro dv
    obtain ⟨r,rm,rd⟩ :=
      qp.prime.exists_mem_finset_dvd (show q∣∏ i∈D,(i+1) from dv)
    obtain ⟨rb,rp,_⟩ := aub_spec m (sub rm)
    have lt := asc_step rp (by omega) qp (by omega) rd
    have top : r<2^b := (mem_filter.mp rm).2
    omega
  exact co

theorem aub_cap (m : T∈ascCandidates S p) (b : ℕ) :
    let D := aubSmall T b
    shiftProduct D∣ascPay S T*(∏ q∈D,q) := by
  intro D
  have sub : D⊆T := aub_small T b
  have small : shiftProduct D∣shiftProduct T :=
    prod_dvd_prod_of_subset _ _ (fun i : ℕ => i+1) sub
  have hit : shiftProduct D∣arnU p*shiftProduct T := dvd_mul_of_dvd_right small _
  rw [asc_balance m,←prod_sdiff sub,←mul_assoc,mul_right_comm] at hit
  have co := aub_coprime m b
  exact co.dvd_of_dvd_mul_right hit

#print axioms aub_small
#print axioms aub_floor
#print axioms aub_bound
#print axioms aub_coprime
#print axioms aub_cap

end FiveSeedForest
