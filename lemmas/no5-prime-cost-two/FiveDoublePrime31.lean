import FiveDoubleAllChecked
import FiveDoubleListProperties
import FiveDoubleSearchSound
import FiveDoubleInterval
import FiveSingleCostClassification
import FiveBinarySourceExclusion
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
open SingleVertexTable (links anchored)
set_option maxHeartbeats 3000000
theorem prime_cost_two_owns_31 {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (other : d≠7) (cheap : oddCost S (blockForest n S d)≤2) :
    31∈blockForest n S d := by
  classical
  by_contra no31
  let T:=blockForest n S d
  let P:=oddPrice S T
  let B:=DoublePrimeTable.bound P
  let U:=T.filter (·<B)
  have notOne:=mt (single_cost_exact_index D big h13 ids pr.one_lt).mp other
  have pm : P∈DoublePrimeTable.prices:=price_pair_options D (show oddCost S (blockForest n S d)=2 by omega)
  have wide : 128≤B:=(show ∀k∈DoublePrimeTable.prices,128≤DoublePrimeTable.bound k by decide) P pm
  obtain ⟨order,total,min,odd,props⟩:=double_list_properties pm
  obtain ⟨coverage,audit⟩:=DoublePrimeTable.all_checked pm
  have found:=double_cover_bridge D big h13 ids pr.one_lt no31 total coverage
  have co (r : ℕ) (rm : r∈U) : r∈DoublePrimeTable.pool P:=
    List.mem_toFinset.mp (found r (mem_filter.mp rm).1 (mem_filter.mp rm).2)
  have kids (r : ℕ) (rm : r∈U) (q : ℕ) (qm : q∈DoublePrimeTable.pool P) (e : links r q=true) : q∈U ∧ q<r := by
    obtain ⟨qp,q2,qs⟩:=props q qm
    obtain ⟨qt,lt⟩:=pool_child D (mem_filter.mp rm).1 qp q2 qs e
    exact ⟨mem_filter.mpr ⟨qt,lt.trans (mem_filter.mp rm).2⟩,lt⟩
  have uniq (r : ℕ) (rm : r∈U) (s : ℕ) (sm : s∈U) (q : ℕ) (qm : q∈DoublePrimeTable.pool P) :=
    pool_unique D (mem_filter.mp rm).1 (mem_filter.mp sm).1 (props q qm).1 (props q qm).2.1 (props q qm).2.2
  have spend (t : List ℕ) (nd : t.Nodup) (inc : t.toFinset⊆U) : DoublePrimeTable.paid P t∣P := by
    have sub : t.toFinset⊆T:=inc.trans (filter_subset _ _)
    have h : DoublePrimeTable.paid P t=oddPrice S t.toFinset:=list_gcd_product D t nd sub
    rw [h]
    exact subset_price_dvd sub
  obtain ⟨t,nd,eq,done⟩:=extract_double_leaf U co order kids uniq spend audit
  have anchor:=variable_anchor D big h13 ids pr.one_lt wide t eq
  obtain ⟨w,wm,no⟩:=double_excess_false D ids pr other cheap t nd wide min odd eq
  have yes : (DoublePrimeTable.ratios P).all (DoublePrimeTable.excess P t)=true:=by
    simpa [DoublePrimeTable.finish,anchor] using done
  have clash:=List.all_eq_true.mp yes w wm
  rw [no] at clash
  contradiction

theorem unique_cheap_prime {n d e : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (ids : d∣padicValNat 2 n) (ies : e∣padicValNat 2 n) (pd : d.Prime) (pe : e.Prime)
    (od : d≠7) (oe : e≠7)
    (cd : oddCost S (blockForest n S d)≤2) (ce : oddCost S (blockForest n S e)≤2) : d=e := by
  by_contra ne
  exact disjoint_left.mp (block_forests_disjoint D ids ies ne)
    (prime_cost_two_owns_31 D big h13 ids pd od cd) (prime_cost_two_owns_31 D big h13 ies pe oe ce)

theorem prime_cost_three_mod_four {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pd : d.Prime) (od : d≠7) (res : n.factorization 11%4=2) :
    3≤oddCost S (blockForest n S d) := by
  by_contra! low
  exact (binary_excludes_31 D ((block_dvd pd.pos).trans (binary_lift D ids)) res).2
    (prime_cost_two_owns_31 D big h13 ids pd od (by omega))
end FiveSeedForest
#print axioms FiveSeedForest.prime_cost_two_owns_31
#print axioms FiveSeedForest.unique_cheap_prime
#print axioms FiveSeedForest.prime_cost_three_mod_four
