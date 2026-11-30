import FiveSingleSearchSound
import FiveSingleSearchInterval
import FiveBinaryExclusive43
import FiveSingleSearch11
import FiveSingleSearch17
import FiveSingleSearch19
import FiveSingleSearch41
import FiveSingleSearch53
import FiveSingleSearch79
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog Finset SingleVertexTable
set_option maxHeartbeats 2800000

theorem single_cost_exact_index {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n) (gt : 1<d) :
    oddCost S (blockForest n S d)≤1 ↔ d=7 := by
  classical
  constructor
  · intro cheap
    let T:=blockForest n S d
    let U:=T.filter (·<32768)
    let p:=oddPrice S T
    have pm : p∈singlePrices:=single_price_mem D ids gt cheap
    have pr : p.Prime:=(show ∀k∈singlePrices,k.Prime by decide) _ pm
    obtain ⟨order,props⟩:=pool_properties pm
    have audit : walk p (pool p) []=true := by
      have cases : p=11 ∨ p=17 ∨ p=19 ∨ p=41 ∨ p=53 ∨ p=79 := by simpa only [singlePrices,mem_insert,mem_singleton] using pm
      rcases cases with e|e|e|e|e|e <;> rw [e]
      exacts [search11,search17,search19,search41,search53,search79]
    have co (r : ℕ) (rm : r∈U) : r∈pool p:=List.mem_toFinset.mp (small_vertices_covered D big h13 ids gt cheap r (mem_filter.mp rm).1 (mem_filter.mp rm).2)
    have kids (r : ℕ) (rm : r∈U) (q : ℕ) (qm : q∈pool p) (e : links r q=true) : q∈U ∧ q<r := by
      obtain ⟨qp,q2,qs⟩:=props q qm
      obtain ⟨qt,lt⟩:=pool_child D (mem_filter.mp rm).1 qp q2 qs e
      exact ⟨mem_filter.mpr ⟨qt,lt.trans (mem_filter.mp rm).2⟩,lt⟩
    have uniq (r : ℕ) (rm : r∈U) (s : ℕ) (sm : s∈U) (q : ℕ) (qm : q∈pool p) :=
      pool_unique D (mem_filter.mp rm).1 (mem_filter.mp sm).1 (props q qm).1 (props q qm).2.1 (props q qm).2.2
    have one (r : ℕ) (rm : r∈U) (s : ℕ) (sm : s∈U) (es : links s p=true) (er : links r p=true) : s=r :=
      price_spender_unique cheap (price_belongs D pr rfl) pr (mem_filter.mp sm).1 (mem_filter.mp rm).1 ((links_iff _ _).mp es) ((links_iff _ _).mp er)
    obtain ⟨t,nd,eq,done⟩:=extract_search_leaf U co order kids uniq one audit
    have anchor:=forced_anchor D big h13 ids gt t eq
    obtain ⟨w,wm,no⟩:=excess_false D ids gt cheap t nd eq
    have fail : (ratios p).all (excess p t)≠true:=fun h => by have hs:=List.all_eq_true.mp h w wm;rw [no] at hs; contradiction
    have clean : 7∉t ∧ 31∉t:=by
      simpa [finish,anchor,Bool.eq_false_iff.mpr fail] using done
    have excluded (r : ℕ) (small : r<32768) (nm : r∉t) : r∉T := fun m => nm (List.mem_toFinset.mp (eq.symm ▸ mem_filter.mpr ⟨m,small⟩))
    exact (single_cost_index_or_small_prime D ids gt cheap).resolve_right (not_or.mpr ⟨excluded 7 (by decide) clean.1,excluded 31 (by decide) clean.2⟩)
  · rintro rfl
    exact (seventh_cost D ids).1.le

theorem single_layer_exact {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    costLayer n S 1=if 7∣padicValNat 2 n then {7} else ∅ := by
  classical
  ext d
  constructor
  · intro m
    obtain ⟨ids,gt,cheap⟩:=layer_spec m
    have e:=(single_cost_exact_index D big h13 ids gt).mp cheap
    subst d
    simp [ids]
  · by_cases sep : 7∣padicValNat 2 n
    · simpa only [if_pos sep,mem_singleton] using (show d=7 → d∈costLayer n S 1 by
        rintro rfl
        refine mem_filter.mpr ⟨?_,(seventh_cost D sep).1.le⟩
        apply mem_erase.mpr
        have nn:=D.residue
        exact ⟨by decide,Nat.mem_divisors.mpr ⟨sep,by omega⟩⟩)
    · simp [sep]

end FiveSeedForest
#print axioms FiveSeedForest.single_cost_exact_index
#print axioms FiveSeedForest.single_layer_exact
