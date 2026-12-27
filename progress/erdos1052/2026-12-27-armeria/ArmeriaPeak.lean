import ArctotisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n : ℕ} {S : Finset ℕ}

theorem arm_peak {m : ℕ} (hm : 1<m) :
    ∃ p : ℕ,p.Prime ∧ p∣m ∧ ∀ a : ℕ,a.Prime → a∣m → a≤p := by
  have nz : m≠0 := by omega
  have ne : m.primeFactors.Nonempty :=
    ⟨m.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd m,nz⟩⟩
  have mem := m.primeFactors.max'_mem ne
  obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp mem
  exact ⟨_,pp,dv,fun a ap ad => Finset.le_max' _ a (Nat.mem_primeFactors.mpr ⟨ap,ad,nz⟩)⟩

theorem arm_start (D : Data n S) (large : 17≤padicValNat 2 n) :
    ∃ p : ℕ,p.Prime ∧ p∣padicValNat 2 n ∧ 13≤p ∧ p%6=1 ∧
      ∀ a : ℕ,a.Prime → a∣padicValNat 2 n → a≤p := by
  obtain ⟨p,pp,dv,high⟩ := arm_peak (show 1<padicValNat 2 n by omega)
  obtain ⟨t,td,tp,big,_⟩ := aph_start D large
  exact ⟨p,pp,dv,big.trans (high t tp td),index_one_mod_six D pp dv,high⟩

#print axioms arm_peak
#print axioms arm_start

end FiveSeedForest
