import FivePrice901CutCoverage
import FivePrice901CutDone
import FivePrice901HighInterval
import FivePrice361LowerPrunedWalk
import FiveDoubleTail
import FiveDoublePrimeOwnedPair

namespace Price901Cut
open FiveSeedForest FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 5800000
set_option maxRecDepth 18000

private theorem replay (rs t : List ℕ) :
    lowerPrunedWalk pool 901 finish above below required rs t=walk rs t := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih => simp only [lowerPrunedWalk,walk,ih] <;> rfl

theorem classification {n d : ℕ} {S : Finset ℕ} (F : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (large : 64≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=901)
    (has31 : 31∈blockForest n S d) :
    ∃t∈cuts,t.toFinset=(blockForest n S d).filter (·<131072) := by
  classical
  let T:=blockForest n S d
  let U:=T.filter (·<131072)
  have inc : U⊆T := filter_subset _ _
  have has61 := (binary_owns_31_pair F big h13 ids pr.pos has31).1
  have small (r : ℕ) (hr : r∈U) : r∈pool :=
    List.mem_toFinset.mp (price901_cut_cover F big h13 ids pr.one_lt price r
      (inc hr) (mem_filter.mp hr).2)
  have requiredOK (q : ℕ) (hq : required q=true) : q∈U := by
    simp only [required,Bool.or_eq_true,beq_iff_eq] at hq
    rcases hq with rfl|rfl
    · exact mem_filter.mpr ⟨has31,by decide⟩
    · exact mem_filter.mpr ⟨has61,by decide⟩
  have links (r q : ℕ) (hr : r∈U) (hq : q∈pool) (edge : Price361No127.links r q=true) :
      q∈U ∧ q<r := by
    obtain ⟨qp,q2,away⟩ := price901_cut_pool_properties q hq
    obtain ⟨qt,lt⟩ := pool_child F (inc hr) qp q2 away edge
    exact ⟨mem_filter.mpr ⟨qt,lt.trans (mem_filter.mp hr).2⟩,lt⟩
  have unique (r s : ℕ) (ru : r∈U) (su : s∈U) (q : ℕ) (qm : q∈pool)
      (sq : Price361No127.links s q=true) (rq : Price361No127.links r q=true) : s=r := by
    have qo : q∈ordinary n S := (mem_filter.mp (inc (links r q ru qm rq).1)).1
    have ro : r∈ordinary n S := (mem_filter.mp (inc ru)).1
    have so : s∈ordinary n S := (mem_filter.mp (inc su)).1
    obtain ⟨qn,q2,qs⟩ := mem_filter.mp qo
    by_contra ne
    have e1 : q∣s+1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp sq)
    have e2 : q∣r+1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp rq)
    exact separated F (mem_filter.mp so).1 (mem_filter.mp ro).1 ne
      (Nat.prime_of_mem_primeFactors qn) q2 qs
      (show q∣sourceFactor n s by rwa [ordinary_factor F so])
      (show q∣sourceFactor n r by rwa [ordinary_factor F ro])
  have pay (t : List ℕ) (nd : t.Nodup) (sub : t.toFinset⊆U) :
      walkPaid 901 t=oddPrice S t.toFinset := by
    have g := list_gcd_product F (F:=block d) t nd (sub.trans inc)
    change walkPaid (oddPrice S T) t=oddPrice S t.toFinset at g
    rwa [price] at g
  have spend (t : List ℕ) (nd : t.Nodup) (sub : t.toFinset⊆U) : walkPaid 901 t∣901 := by
    rw [pay t nd sub,←price]
    exact subset_price_dvd (sub.trans inc)
  have positive (t : List ℕ) (sub : t.toFinset⊆U) : ∀q∈t,0<q := by
    intro q qt
    have qo : q∈ordinary n S := (mem_filter.mp (inc (sub (List.mem_toFinset.mpr qt)))).1
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp qo).1).pos
  have high := (prime_price901_interval F ids pr (by omega : d≠2) large price).2
  change abundance T≤(2703:ℚ)/2048 at high
  have noHigh (t : List ℕ) (nd : t.Nodup) (sub : t.toFinset⊆U) : above t=false := by
    have mono' : abundance t.toFinset≤abundance T := by
      apply prod_le_prod_of_subset_of_one_le (sub.trans inc)
      · intro r _
        positivity
      · intro r _ _
        exact le_add_of_nonneg_right (by positivity)
    exact decide_eq_false (not_lt_of_ge (price901_cut_upper_bound t nd (positive t sub) (mono'.trans high)))
  have roughHeads : (smallHeads U).card≤pool.length := by
    have sub : smallHeads U⊆pool.toFinset := fun q mq =>
      List.mem_toFinset.mpr (small q (mem_filter.mp mq).1)
    exact (card_le_card sub).trans (List.toFinset_card_le pool)
  have roughCost : oddCost S (T\U)≤2 := by
    have h := two_cost_remaining F inc cheap
    apply h.trans
    by_cases big : 79<oddPrice S U <;> by_cases some : 1<oddPrice S U <;>
      simp [remainingTwo,big,some]
  have noLow (rs t : List ℕ) (nd : (rs++t).Nodup) (coverage : ∀r∈U,r∈rs++t) :
      below rs t=false := by
    let a:=rs++t
    by_cases zero : 0∈a
    · have z : a.prod=0 := List.prod_eq_zero (by simpa using zero)
      unfold below
      change (decide ((a.map (·+1)).prod*2048*18446744073709551616*D <
        a.prod*2703*18446744073709551615*(D-(16*(131072-1)+42*131072*64))) : Bool)=false
      rw [z]
      simp
    · have pos : ∀r∈a,0<r := fun r hr => Nat.pos_of_ne_zero (fun eq => zero (eq ▸ hr))
      have mono := list_abundance_mono pos (fun r hr => List.mem_toFinset.mpr (coverage r hr))
      have tail := price901_cut_deficit (b:=17) F ids pr large (by decide) (by decide) price
        roughHeads roughCost
      let L:ℚ:=(2703:ℚ)/2048*(18446744073709551615/18446744073709551616)
      change 1-abundance U/L ≤ 16/(21*(2:ℚ)^17)+2*((pool.length+2:ℕ):ℚ)/((2:ℚ)^17-1) at tail
      have better : 1-abundance a.toFinset/L≤1-abundance U/L :=
        sub_le_sub_left (div_le_div_of_nonneg_right mono (by norm_num [L])) _
      have lower := price901_cut_cross_bound a nd pos (by decide : 1<131072) (better.trans tail)
      apply decide_eq_false
      apply not_lt_of_ge
      change a.prod*2703*18446744073709551615*(D-(16*(131072-1)+42*131072*64)) ≤
        (a.map (·+1)).prod*2048*18446744073709551616*D at lower
      exact lower
  have certified := (replay pool []).trans Price901Cut.checkedWalk
  obtain ⟨t,nd,eq,done⟩ := extract_price361_pruned_leaf pool 901 finish above below required U
    small (by decide +kernel) (fun r ru q qu e => links r q ru qu e)
    (fun r ru s su q qu e1 e2 => unique r s ru su q qu e1 e2)
    spend requiredOK noHigh noLow certified
  have sub : t.toFinset⊆U := eq ▸ subset_rfl
  have eqPaid : paid t=oddPrice S U := (pay t nd sub).trans (congrArg (oddPrice S) eq)
  have cost := two_cost_remaining F inc cheap
  rw [←eqPaid] at cost
  have headBound : (smallHeads U).card=(SingleVertexTable.forestHeads t).length := by
    rw [←eq]
    exact head_count t nd
  have room := price901_cut_deficit (b:=17) F ids pr large (by decide) (by decide) price
    headBound.le cost
  change 1-abundance U/((2703:ℚ)/2048*(18446744073709551615/18446744073709551616)) ≤
    16/(21*(2:ℚ)^17)+2*(((SingleVertexTable.forestHeads t).length+remainingTwo (paid t):ℕ):ℚ)/((2:ℚ)^17-1) at room
  rw [←eq] at room
  have lower := price901_cut_cross_bound t nd (positive t sub) (by decide : 1<131072) room
  have nLow : (decide ((t.map (·+1)).prod*2048*18446744073709551616*D <
      t.prod*2703*18446744073709551615*(D-loss t)) : Bool)=false := by
    apply decide_eq_false
    apply not_lt_of_ge
    simpa [D,loss,highDenominator,highLoss,remainingTwo,SingleVertexTable.forestHeads,
      Price901Cut.links,SingleVertexTable.links] using lower
  have a := variable_anchor F big h13 ids pr.one_lt (by decide : 128≤131072) t eq
  have anchor : parents.all (fun z => !t.contains z.1 || t.contains z.2)=true := a
  have mem : t∈cuts := by
    apply List.contains_iff_mem.mp
    rw [finish,anchor] at done
    simpa [Price901Cut.outside,noHigh t nd sub,nLow] using done
  exact ⟨t,mem,eq⟩

theorem cut_count : cuts.length=171 := by decide +kernel

end Price901Cut

#print axioms Price901Cut.classification

#print axioms Price901Cut.cut_count
