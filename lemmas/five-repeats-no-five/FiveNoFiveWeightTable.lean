import FiveNoFiveWeighted
import FiveNoFiveTightMass

namespace FiveNoFive
open Finset

def forestRow (s : List ℕ) (kids : ℕ → List ℕ) (U V : ℕ → ℚ) (p : ℕ) : Bool :=
  decide (1 ≤ U p) && decide (1 ≤ V p) &&
    (kids p).all (fun q => trialPrime q && !(q==2) && !(s.contains q) &&
      ((p+1)%q==0) && decide (q≤p)) &&
    decide ((1 + 1/(p:ℚ)) * V p ≤ U p * ∏ q ∈ (kids p).toFinset, V q)

theorem weighted_table_bound {n t : ℕ} {S : Finset ℕ} (D : Data n S)
    (s T : List ℕ) (set : S=s.toFinset) (kids : ℕ → List ℕ) (U V : ℕ → ℚ)
    (ok : T.all (forestRow s kids U V)=true) (within : small (ordinary n S) t ⊆ T.toFinset) :
    abundance (small (ordinary n S) t) ≤ ∏ p ∈ T.toFinset, U p := by
  have row (p : ℕ) (pm : p∈T.toFinset) := List.all_eq_true.mp ok p (List.mem_toFinset.mp pm)
  simp only [forestRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at row
  apply low_forest_product D T.toFinset (fun p => (kids p).toFinset) U V within
  · intro p pm q qm
    obtain ⟨⟨⟨⟨pr,ne⟩,no⟩,dv⟩,le⟩ := (row p pm).1.2 q (List.mem_toFinset.mp qm)
    exact ⟨trialPrime_sound pr, fun eq => by simp [eq] at ne,
      fun h => by
                    have claim := List.contains_iff_mem.mpr (List.mem_toFinset.mp (set ▸ h))
                    rw [claim] at no
                    contradiction,
      Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp dv),le⟩
  · exact fun p pm => (row p pm).1.1.1
  · exact fun p pm => (row p pm).1.1.2
  · exact fun p pm => (row p pm).2

/-- Use the exact low product and bound the remaining forest by its terminal count. -/
theorem weighted_mass {n t : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    {s : List ℕ} (set : S=s.toFinset) (tp : 2≤t) (e : ℕ → ℕ) (floor : ∀p∈S,e p≤n.factorization p)
    (cs : List Cell) (ok : cs.all (Cell.valid s)=true)
    (cover : small (ordinary n S) t⊆(cs.flatMap Cell.entries).toFinset)
    (K : Finset ℕ) (known : ∀k∈K,k≠0 ∧ (2*k≤t+1 ∨ 2*k-1∉ordinary n S) ∧ k.primeFactors⊆insert 2 S)
    {delta bound : ℚ} (hi : abundance (small (ordinary n S) t) ≤ bound)
    (cap : 2*(((terminalEntries cs).length:ℚ)/t+terminalRatio t*(geomTotal (insert 2 S)-reciprocal K))≤delta)
    (numeric : (1+1/(2:ℚ)^25)*repeatCeiling S e*bound<2*(1-delta)) : False := by
  have evenShift (p : ℕ) (pm : p∈ordinary n S) : 2∣p+1 := by
    obtain ⟨mem,p2,_⟩ := Finset.mem_filter.mp pm
    exact even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors mem).odd_of_ne_two p2).add_one
  have ct := (card_le_card (actual_terminal_cover D set cs ok cover)).trans (List.toFinset_card_le ..)
  exact bound_from_mass D big e floor ((sharp_high_reciprocal (actual_forest D) evenShift tp K known ct).trans cap) hi numeric

end FiveNoFive
#print axioms FiveNoFive.weighted_mass
