import AmbrosiaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def angRoots (d : ℕ) : Finset ℕ := (range d).filter fun t => t^2+t+1 ≡ 0 [MOD d]

noncomputable def angGood (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun d => Squarefree d ∧ d.Coprime 6

noncomputable def angPairs (N : ℕ) : Finset (ℕ×ℕ) :=
  (angGood N).biUnion fun d => ({d} : Finset ℕ) ×ˢ angRoots d

noncomputable def angBox (N : ℕ) : Finset (ℤ×ℤ) :=
  (Icc (-(N.sqrt:ℤ)) (N.sqrt:ℤ)) ×ˢ (Icc (-(N.sqrt:ℤ)) (N.sqrt:ℤ))

structure AngCode (d t : ℕ) (a c : ℤ) : Prop where
  line : (d:ℤ)∣a-(t:ℤ)*c
  norm : ∃ k : ℕ, 0<k ∧ k≤3 ∧ a^2+a*c+c^2=(k:ℤ)*d

theorem ang_mem {N d t : ℕ} :
    (d,t)∈angPairs N ↔ d∈angGood N ∧ t∈angRoots d := by
  simp only [angPairs,mem_biUnion,mem_product,mem_singleton]
  constructor
  · rintro ⟨b,hb,eq,ht⟩
    subst b
    exact ⟨hb,ht⟩
  · exact fun h => ⟨d,h.1,rfl,h.2⟩

theorem ang_good {N d : ℕ} (hd : d∈angGood N) :
    0<d ∧ d≤N ∧ Squarefree d ∧ d.Coprime 6 := by
  obtain ⟨rng,h⟩ := mem_filter.mp hd
  exact ⟨(mem_Icc.mp rng).1,(mem_Icc.mp rng).2,h⟩

#print axioms ang_mem
#print axioms ang_good

end FiveSeedForest
