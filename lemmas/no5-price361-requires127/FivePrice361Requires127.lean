import FivePrice361WalkSound
import FivePrice361CoverSound
import FiveDoubleInterval
import FiveDoublePrimeOwnedPair

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset Price361No127
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

/-- At price 19², a prime-index binary component containing 31 also
contains 127. The finite search covers ordinary primes below 32768 and
uses the previously proved bound on abundance above the cutoff. -/
theorem price361_requires_127 {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (other : d≠7) (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361)
    (has31 : 31∈blockForest n S d) : 127∈blockForest n S d := by
  classical
  by_contra no127
  let T:=blockForest n S d
  let U:=T.filter (·<32768)
  have small (r : ℕ) (rm : r∈U) : r∈pool:=List.mem_toFinset.mp
    (price361_cover D big h13 ids pr.one_lt price no127 r (mem_filter.mp rm).1 (mem_filter.mp rm).2)
  have kids (r : ℕ) (rm : r∈U) (q : ℕ) (qm : q∈pool) (e : links r q=true) : q∈U ∧ q<r := by
    obtain ⟨qp,q2,qs⟩:=price361_pool_properties q qm
    obtain ⟨qt,lt⟩:=pool_child D (mem_filter.mp rm).1 qp q2 qs e
    exact ⟨mem_filter.mpr ⟨qt,lt.trans (mem_filter.mp rm).2⟩,lt⟩
  have uniq (r : ℕ) (rm : r∈U) (s : ℕ) (sm : s∈U) (q : ℕ) (qm : q∈pool) :=
    pool_unique D (mem_filter.mp rm).1 (mem_filter.mp sm).1
      (price361_pool_properties q qm).1 (price361_pool_properties q qm).2.1 (price361_pool_properties q qm).2.2
  have spend (t : List ℕ) (nd : t.Nodup) (inc : t.toFinset⊆U) : paid t∣361 := by
    have sub : t.toFinset⊆T := inc.trans (filter_subset _ _)
    have h := list_gcd_product D t nd sub
    change (t.map (fun r => Nat.gcd (oddPrice S T) (r+1))).prod=oddPrice S t.toFinset at h
    change oddPrice S T=361 at price
    rw [price] at h
    change paid t=oddPrice S t.toFinset at h
    rw [h,←price]
    exact subset_price_dvd sub
  obtain ⟨t,nd,eq,done⟩ := extract_price361_leaf U small (by decide +kernel) kids uniq spend checkedWalk
  have a := variable_anchor D big h13 ids pr.one_lt (by decide : 128≤32768) t eq
  have ha : anchored t=true := a
  have has61 := (binary_owns_31_pair D big h13 ids pr.pos has31).1
  have t31 : 31∈t := List.mem_toFinset.mp (eq.symm ▸ mem_filter.mpr ⟨has31,by decide⟩)
  have t61 : 61∈t := List.mem_toFinset.mp (eq.symm ▸ mem_filter.mpr ⟨has61,by decide⟩)
  have excessYes : excess t=true := by simpa [finish,t31,t61,ha] using done
  have eq' : t.toFinset=T.filter (·<DoublePrimeTable.bound (oddPrice S T)) := by
    rw [show oddPrice S T=361 from price]
    exact eq
  have min : 3≤DoublePrimeTable.bits (oddPrice S T) := by rw [show oddPrice S T=361 from price]; decide
  have odd : Odd (DoublePrimeTable.bits (oddPrice S T)) := by
    rw [show oddPrice S T=361 from price]
    exact ⟨7,by decide⟩
  have wide : 128≤DoublePrimeTable.bound (oddPrice S T) := by rw [show oddPrice S T=361 from price]; decide
  obtain ⟨w,wm,notExcess⟩ := double_excess_false D ids pr other cheap t nd wide min odd eq'
  rw [price] at wm notExcess
  have ratios : DoublePrimeTable.ratios 361=[(1083,1024)] := by decide +kernel
  have value : w=(1083,1024) := by simpa [ratios] using wm
  rw [value] at notExcess
  have no : excess t=false := notExcess
  rw [excessYes] at no
  exact Bool.noConfusion no

end FiveSeedForest
#print axioms FiveSeedForest.price361_requires_127
