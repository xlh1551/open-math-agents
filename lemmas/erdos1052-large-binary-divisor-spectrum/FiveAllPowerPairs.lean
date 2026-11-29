import FivePairComplementChecks
import FiveLargeDivisorSpectrum
namespace FiveAllPowerPairs
open FiveNoFive FiveExceptionalBlocks FivePairPowers FiveBothOrders FermatSquarefree Finset
private def primeAt (d : ℕ) := if d=1524397 then 27439147 else if d=7584157 then 136514827 else 525904723
private theorem rowValue (S : Finset ℕ) : ∀t∈exceptionalRows S, t.2=primeAt t.1 := by
  unfold exceptionalRows
  split <;> decide

theorem two_large {n p r i j : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pp : p.Prime) (rp : r.Prime) (ne : p≠r)
    (p4 : p%4=3) (r4 : r%4=3) (da : p^(i+1)*r^(j+1)∣padicValNat 2 n) :
    2≤(large (block (p^(i+1)*r^(j+1))).primeFactors billionThreshold).card := by
  classical
  let d := p^(i+1)*r^(j+1)
  let F := (block d).primeFactors
  let L := large F billionThreshold
  have pos : 0<d := Nat.mul_pos (pow_pos pp.pos _) (pow_pos rp.pos _)
  have many : 2≤F.card := split_of_four D pos da (block_mod p r i j pp rp ne p4 r4)
  have full := (block_dvd pos).trans (binary_lift D da)
  have small (q : ℕ) (qm : q∈F) (cap : q≤billionThreshold) : (d,q)∈exceptionalRows S := by
    obtain ⟨e,f,row⟩ := small_case D big h13 pp rp p4 r4 da qm cap
    simpa [d,e,f] using row
  change 2≤L.card
  by_contra! few
  obtain ⟨q,qm,cap⟩ : ∃q∈F,q≤billionThreshold := by
    by_contra! none
    have all : L=F := Finset.filter_true_of_mem none
    rw [all] at few
    omega
  have row := small q qm cap
  have singleton (s : ℕ) (sm : s∈F) (sc : s≤billionThreshold) : s=q :=
    (rowValue S (d,s) (small s sm sc)).trans (rowValue S (d,q) row).symm
  obtain ⟨R,rm,neR⟩ := exists_mem_ne (show 1<F.card by omega) q
  have high : billionThreshold<R := by
    by_contra! sm
    exact neR (singleton R rm sm)
  have rL : R∈L := mem_filter.mpr ⟨rm,high⟩
  have seteq : F={q,R} := by
    apply eq_of_subset_of_card_le _ (card_le_two.trans many)
    intro s sm
    by_cases less : s≤billionThreshold
    · exact mem_insert.mpr (Or.inl (singleton s sm less))
    · have sl : s∈L := mem_filter.mpr ⟨sm,by omega⟩
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((card_le_one.mp (by omega : L.card≤1)) s sl R rL)))
  have sf := (seed_squarefree D).squarefree_of_dvd full
  have prod := Nat.prod_primeFactors_of_squarefree sf
  change (∏s∈F,s)=block d at prod
  rw [seteq,prod_pair neR.symm] at prod
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp rm
  have two : R≠2 := by change 1000000000<R at high;omega
  have om : R∈ordinary n S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨prime,to_n prime two ((div.trans full).trans (seed D)),D.perfect.2.ne'⟩,
      two,fun s => repeated_avoids_seed D s (div.trans full)⟩
  exact FivePairComplementChecks.impossible D row om prod.symm
end FiveAllPowerPairs
#print axioms FiveAllPowerPairs.two_large
