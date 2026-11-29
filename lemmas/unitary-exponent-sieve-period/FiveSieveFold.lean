import FivePeriodRow
namespace FiveLeafProduct

structure SieveState where
  valid : Bool
  last : ℕ
  count : ℕ
  numerator : ℕ
  denominator : ℕ
  deriving DecidableEq

def sieveStep (s : SieveState) (p : ℕ) : SieveState :=
  ⟨s.valid && decide (s.last<p), p, s.count+1, s.numerator*(p-1), s.denominator*p⟩

theorem sieveFold_sound (L : List ℕ) (s : SieveState)
    (good : (L.foldl sieveStep s).valid=true) :
    s.valid=true ∧ L.Nodup ∧ (∀ p∈L, s.last<p) ∧
    (L.foldl sieveStep s).count=s.count+L.length ∧
    (L.foldl sieveStep s).numerator=s.numerator*(L.map (fun p => p-1)).prod ∧
    (L.foldl sieveStep s).denominator=s.denominator*L.prod := by
  induction L generalizing s with
  | nil => simpa using good
  | cons q qs ih =>
    simp only [List.foldl_cons] at good ⊢
    obtain ⟨start,nd,above,ct,num,den⟩ := ih (sieveStep s q) good
    change (s.valid && decide (s.last<q))=true at start
    rw [Bool.and_eq_true] at start
    obtain ⟨valid,lt⟩ := start
    have small := of_decide_eq_true lt
    change ∀ p∈qs, q<p at above
    refine ⟨valid,List.nodup_cons.mpr ⟨fun qm => (Nat.lt_irrefl q) (above q qm),nd⟩,?_,?_,?_,?_⟩
    · intro p mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact small
      · exact small.trans (above p tail)
    · simp only [sieveStep,List.length_cons] at ct ⊢
      omega
    · simpa only [sieveStep,List.map_cons,List.prod_cons,Nat.mul_assoc] using num
    · simpa only [sieveStep,List.prod_cons,Nat.mul_assoc] using den

end FiveLeafProduct
