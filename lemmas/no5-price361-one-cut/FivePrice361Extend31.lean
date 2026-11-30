import FivePrice361Extend31Cover
import FivePrice361Extend31WalkDone
import FivePrice361ExtendedPrimes
import FivePrice361HighInterval
import FivePrice361CutWalkSound

namespace Price361Extend31
open FiveSeedForest FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
open Price361ExtendedWalk31 (pool base paid possible above D loss outside cuts finish required walk)
set_option maxHeartbeats 5800000
set_option maxRecDepth 18000

private theorem replay (rs t : List ℕ) :
    prunedWalk pool 361 finish above required rs t=walk rs t := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih => simp only [prunedWalk,walk,ih] <;> rfl

theorem excludes_without_131071 {n d : ℕ} {S : Finset ℕ} (F : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (large : 64≤d)
    (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=361) :
    (blockForest n S d).filter (·<131072)≠initial := by
  classical
  intro smallCut
  let T:=blockForest n S d
  let U:=T.filter (·<2147483648)
  have inc : U⊆T := filter_subset _ _
  have covered := cover F price smallCut
  have small (r : ℕ) (hr : r∈U) : r∈pool :=
    List.mem_toFinset.mp ((show initial∪entries⊆pool.toFinset by decide +kernel) (covered hr))
  have requiredOK (q : ℕ) (hq : required q=true) : q∈U := by
    have mem : q∈initial := (show base.toFinset⊆initial by decide +kernel)
      (List.mem_toFinset.mpr (List.contains_iff_mem.mp hq))
    have r : q∈T.filter (·<131072) := smallCut.symm ▸ mem
    obtain ⟨rt,low⟩ := mem_filter.mp r
    exact mem_filter.mpr ⟨rt,low.trans (by decide : 131072<2147483648)⟩
  have links (r q : ℕ) (hr : r∈U) (hq : q∈pool) (edge : Price361No127.links r q=true) :
      q∈U ∧ q<r := by
    have qm : q∈Price361ExtendedPrimes.linked31 :=
      (show ∀r∈pool,∀q∈pool,Price361No127.links r q=true →
        q∈Price361ExtendedPrimes.linked31 by decide +kernel) r (small r hr) q hq edge
    have qp := Price361ExtendedPrimes.prime_linked31 q qm
    have away : FiveNoFive.outside q :=
      (show ∀q∈pool, q∉({11,17,19,41,53,79}:Finset ℕ) by decide +kernel) q hq
    have q2 : q≠2 := (show ∀q∈pool,q≠2 by decide +kernel) q hq
    obtain ⟨qt,lt⟩:=pool_child F (inc hr) qp q2 away edge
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
      walkPaid 361 t=oddPrice S t.toFinset := by
    have g := list_gcd_product F (F:=block d) t nd (sub.trans inc)
    change walkPaid (oddPrice S T) t=oddPrice S t.toFinset at g
    rwa [price] at g
  have spend (t : List ℕ) (nd : t.Nodup) (sub : t.toFinset⊆U) : walkPaid 361 t∣361 := by
    rw [pay t nd sub,←price]
    exact subset_price_dvd (sub.trans inc)
  have positive (t : List ℕ) (sub : t.toFinset⊆U) : ∀q∈t,0<q := by
    intro q qt
    have qo : q∈ordinary n S := (mem_filter.mp (inc (sub (List.mem_toFinset.mpr qt)))).1
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp qo).1).pos
  have high := (prime_price361_abundance_cap F ids pr (by omega : d≠2) price).le
  have noHigh (t : List ℕ) (nd : t.Nodup) (sub : t.toFinset⊆U) : above t=false := by
    have mono' : abundance t.toFinset≤abundance T := by
      apply prod_le_prod_of_subset_of_one_le (sub.trans inc)
      · intro r _
        positivity
      · intro r _ _
        exact le_add_of_nonneg_right (by positivity)
    exact decide_eq_false (not_lt_of_ge (high_cut_upper_bound t nd (positive t sub) (mono'.trans high)))
  have certified := (replay pool []).trans Price361ExtendedWalk31.checked
  obtain ⟨t,nd,eq,done⟩ := extract_price361_cut_leaf_generic pool 361 finish above required U
    small (by decide +kernel) (fun r ru q qu e => links r q ru qu e)
    (fun r ru s su q qu e1 e2 => unique r s ru su q qu e1 e2) spend requiredOK noHigh certified
  have sub : t.toFinset⊆U := eq ▸ subset_rfl
  have eqPaid : paid t=oddPrice S U := (pay t nd sub).trans (congrArg (oddPrice S) eq)
  have cost := two_cost_remaining F inc cheap
  rw [←eqPaid] at cost
  have headBound : (smallHeads U).card=(SingleVertexTable.forestHeads t).length := by
    rw [←eq]
    exact head_count t nd
  have room := price361_cut_deficit (b:=31) F ids pr large (by decide) (by decide) price
    headBound.le cost
  change 1-abundance U/((1083:ℚ)/1024*(18446744073709551615/18446744073709551616)) ≤
    16/(21*(2:ℚ)^31)+2*(((SingleVertexTable.forestHeads t).length+remainingTwo (paid t):ℕ):ℚ)/((2:ℚ)^31-1) at room
  rw [←eq] at room
  have lower := high_cut_cross_bound t nd (positive t sub) (by decide : 1<2147483648) room
  have nLow : (decide ((t.map (·+1)).prod*1024*18446744073709551616*D <
      t.prod*1083*18446744073709551615*(D-loss t)) : Bool)=false := by
    apply decide_eq_false
    apply not_lt_of_ge
    simpa [D,loss,highDenominator,highLoss,remainingTwo,SingleVertexTable.forestHeads,
      Price361ExtendedWalk31.links,SingleVertexTable.links] using lower
  simpa [finish,Price361ExtendedWalk31.outside,cuts,noHigh t nd sub,nLow] using done

end Price361Extend31

#print axioms Price361Extend31.excludes_without_131071
