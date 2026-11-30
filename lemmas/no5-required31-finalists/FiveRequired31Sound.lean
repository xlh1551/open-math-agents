import FiveRequired31Table
import FiveDoubleVertexBridge
import FiveDoubleInterval
import FiveDoublePrimeOwnedPair

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset SingleVertexTable
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000

private theorem required31_cover {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n) (gt : 1<d)
    (P : ℕ) (price : oddPrice S (blockForest n S d)=P) :
    let C:=(Required31Table.pool P).toFinset
    (∏q∈C,q)=(Required31Table.pool P).prod →
    Required31Table.Slab P 0 ((Required31Table.bound P+5)/6) →
    ∀r∈blockForest n S d,r<Required31Table.bound P → r∈C := by
  classical
  intro C total coverage
  apply finite_price_vertex_catalog (b:=Required31Table.bits P) (C:=C) D P price
  intro r rm small div
  have ro : r∈ordinary n S:=(mem_filter.mp rm).1
  obtain ⟨m,r2,rs⟩:=mem_filter.mp ro
  have rp:=Nat.prime_of_mem_primeFactors m
  have simpleR:=simple D rp r2 (Nat.dvd_of_mem_primeFactors m) rs
  have res:=D.simpleResidue r m r2 simpleR
  have n3 : r≠3:=fun e => three_outside_proper D ids gt (e ▸ rm)
  have mod3 : r%3≠0:=fun h => n3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have odd:=Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have lower:=rp.two_le
  have e : 6*(r/6)+1=r := by omega
  have hi : r<Required31Table.bound P:=small
  have h:=coverage (r/6) (by omega) (by omega)
  have owner:=known_supplier_rule D big h13 ro
  have good : ¬(Required31Table.bound P≤r ∨ r≤3 ∨ r=19 ∨ r=79) := by
    have q19 : 19∈S := by rcases D.shape with s|s <;> rw [s] <;> decide
    have q79 : 79∈S := by rcases D.shape with s|s <;> rw [s] <;> decide
    have n19 : r≠19:=fun h => rs (h ▸ q19)
    have n79 : r≠79:=fun h => rs (h ▸ q79)
    omega
  have dv : Required31Table.budget P%(r+1)=0 := by
    apply Nat.mod_eq_zero_of_dvd
    change r+1∣Required31Table.bound P*P*(Required31Table.pool P).prod
    rw [←total]
    exact div
  simp only [Required31Table.covered,e,decide_eq_false good,dv,show ((0:ℕ)!=0)=false by decide,owner,Bool.not_true,
    Bool.false_or,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  rcases h with listed|⟨q,_,ql,qh,qd⟩
  · simpa [C] using listed
  · have dvd:=Nat.dvd_of_mod_eq_zero qd
    have parts:=(Nat.dvd_prime rp).mp dvd
    omega

private theorem required31_tail {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (cheap : oddCost S (blockForest n S d)≤2) (t : List ℕ) (nd : t.Nodup) :
    let T:=blockForest n S d
    let P:=oddPrice S T
    let B:=Required31Table.bound P
    3≤Required31Table.bits P → Odd (Required31Table.bits P) →
    t.toFinset=T.filter (·<B) →
    1-1/abundance (T\t.toFinset) ≤ (Required31Table.loss P t:ℚ)/Required31Table.D P := by
  intro T P B min odd eq
  let R:=T\t.toFinset
  have sub : t.toFinset⊆T:=eq ▸ filter_subset _ _
  have pp : walkPaid P t=oddPrice S t.toFinset:=list_gcd_product D t nd sub
  have room : oddCost S R≤Required31Table.leftCost (walkPaid P t):=by
    rw [pp];exact two_cost_remaining D sub cheap
  let H:=(forestHeads t).length
  let C:=Required31Table.leftCost (walkPaid P t)
  have room' : (oddCost S R:ℚ)≤C:=by exact_mod_cast room
  have lb : 1<B:=one_lt_pow₀ (by decide : 1<2) (by omega : Required31Table.bits P≠0)
  have bp : (1:ℚ)<B:=by exact_mod_cast lb
  have diff : (0:ℚ)<B-1:=by linarith
  have poweq : (2:ℚ)^Required31Table.bits P=B:=by dsimp [B,Required31Table.bound];norm_cast
  have raw:=small_forest_tail (F:=block d) D min odd
  change 1-1/abundance (T\T.filter (·<B))≤16/(21*(2:ℚ)^Required31Table.bits P)+2*((smallHeads (T.filter (·<B))).card+oddCost S (T\T.filter (·<B)):ℚ)/((2:ℚ)^Required31Table.bits P-1) at raw
  rw [←eq,head_count t nd,poweq] at raw
  calc
    _ ≤ 16/(21*(B:ℚ))+2*((H:ℚ)+oddCost S R)/(B-1) := raw
    _ ≤ 16/(21*(B:ℚ))+2*((H:ℚ)+C)/(B-1) := by gcongr
    _ = (16*((B:ℚ)-1)+42*B*(H+C:ℚ))/(21*B*(B-1)) := by
      field_simp [diff.ne',show (B:ℚ)≠0 by linarith];ring
    _ = _ := by
      dsimp only [Required31Table.loss,Required31Table.D]
      change _ = ((16*(B-1)+42*B*(H+C):ℕ):ℚ)/(21*B*(B-1):ℕ)
      push_cast [Nat.cast_sub (by omega : 1≤B)]
      rfl

private theorem required31_excess_false {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (pr : d.Prime) (other : d≠7) (cheap : oddCost S (blockForest n S d)≤2)
    (t : List ℕ) (nd : t.Nodup) :
    let T:=blockForest n S d
    let P:=oddPrice S T
    let B:=Required31Table.bound P
    128≤B → 3≤Required31Table.bits P → Odd (Required31Table.bits P) →
    t.toFinset=T.filter (·<B) → ∃w∈DoublePrimeTable.ratios P,Required31Table.excess P t w=false := by
  classical
  intro T P B wide min odd eq
  let R:=T\t.toFinset
  have sub : t.toFinset⊆T:=eq ▸ filter_subset _ _
  have level : 1≤abundance R:=one_le_prod (fun r _ => le_add_of_nonneg_right (by positivity))
  have allpos (r : ℕ) (m : r∈t) : 0<r := by
    have rt:=sub (List.mem_toFinset.mpr m)
    have ro : r∈ordinary n S:=(mem_filter.mp rt).1
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp ro).1).pos
  have mass : abundance T*(t.prod:ℚ)=abundance R*((t.map (·+1)).prod:ℕ) := by
    have prod : abundance R*abundance t.toFinset=abundance T:=prod_sdiff sub
    rw [←prod,mul_assoc,list_abundance t nd allpos]
  obtain ⟨w,wm,lo,hi⟩:=prime_price_ratios D ids pr other cheap
  have ypos : 0<w.2 := by
    rcases List.mem_map.mp (List.mem_filter.mp wm).1 with ⟨j,_,e⟩
    rw [←e];exact pow_pos (by decide) _
  have dp : 0<Required31Table.D P:=by
    change 0<21*B*(B-1);exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨b,c⟩:=interval_consistent ypos dp level mass (required31_tail D cheap t nd min odd eq) lo hi
  exact ⟨w,wm,by simp only [Required31Table.excess,P,T,decide_eq_false b,decide_eq_false c,Bool.false_or]⟩

/-- A verified finite certificate rules out its price if the component contains 31. -/
theorem required31_case_false {n d P : ℕ} {S : Finset ℕ} (F : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n) (ids : d ∣ padicValNat 2 n)
    (prime : d.Prime) (other : d ≠ 7) (cheap : oddCost S (blockForest n S d) ≤ 2)
    (has31 : 31 ∈ blockForest n S d) (price : oddPrice S (blockForest n S d) = P)
    (wide : 128 ≤ Required31Table.bound P)
    (min : 3 ≤ Required31Table.bits P) (odd : Odd (Required31Table.bits P))
    (order : (Required31Table.pool P).Pairwise (· < ·))
    (total : (∏ q ∈ (Required31Table.pool P).toFinset, q) = (Required31Table.pool P).prod)
    (props : ∀ q ∈ Required31Table.pool P, q.Prime ∧ q ≠ 2 ∧ outside q)
    (coverage : Required31Table.Slab P 0 ((Required31Table.bound P + 5) / 6))
    (audit : Required31Table.walk P (Required31Table.pool P) [] = true) : False := by
  classical
  let T := blockForest n S d
  let U := T.filter (· < Required31Table.bound P)
  have price' : oddPrice S T = P := price
  have small (r : ℕ) (hr : r ∈ U) : r ∈ Required31Table.pool P :=
    List.mem_toFinset.mp (required31_cover F big h13 ids prime.one_lt P price total coverage
      r (mem_filter.mp hr).1 (mem_filter.mp hr).2)
  have kids (r : ℕ) (hr : r ∈ U) (q : ℕ) (hq : q ∈ Required31Table.pool P)
      (link : Price361No127.links r q = true) : q ∈ U ∧ q < r := by
    obtain ⟨qp, neq, out⟩ := props q hq
    have edge : SingleVertexTable.links r q = true := link
    obtain ⟨mem, lt⟩ := pool_child F (mem_filter.mp hr).1 qp neq out edge
    exact ⟨mem_filter.mpr ⟨mem, lt.trans (mem_filter.mp hr).2⟩, lt⟩
  have unique (r : ℕ) (hr : r ∈ U) (s : ℕ) (hs : s ∈ U)
      (q : ℕ) (hq : q ∈ Required31Table.pool P) :
      Price361No127.links s q = true → Price361No127.links r q = true → s = r :=
    pool_unique F (mem_filter.mp hr).1 (mem_filter.mp hs).1 (props q hq).1
      (props q hq).2.1 (props q hq).2.2
  have spend (z : List ℕ) (nd : z.Nodup) (inc : z.toFinset ⊆ U) : walkPaid P z ∣ P := by
    have subset : z.toFinset ⊆ T := inc.trans (filter_subset _ _)
    have localPrice := list_gcd_product F z nd subset
    change walkPaid (oddPrice S T) z = oddPrice S z.toFinset at localPrice
    rw [price'] at localPrice
    rw [localPrice, ←price']
    exact subset_price_dvd subset
  have has61 := (binary_owns_31_pair F big h13 ids prime.pos has31).1
  have included (r : ℕ) (h : Required31Table.required r = true) : r ∈ U := by
    simp [Required31Table.required] at h
    rcases h with rfl | rfl
    · exact mem_filter.mpr ⟨has31, by omega⟩
    · exact mem_filter.mpr ⟨has61, by omega⟩
  obtain ⟨t, nd, eq, auditDone⟩ := extract_price361_cut_leaf_generic
    (Required31Table.pool P) P (Required31Table.finish P) (fun _ => false)
    Required31Table.required U small order kids unique spend included (fun _ _ _ => rfl) audit
  have anchored := variable_anchor F big h13 ids prime.one_lt wide t eq
  have witness := required31_excess_false F ids prime other cheap t nd
  dsimp only at witness
  rw [price] at witness
  obtain ⟨w, mem, no⟩ := witness wide min odd eq
  have yes : (DoublePrimeTable.ratios P).all (Required31Table.excess P t) = true := by
    simpa [Required31Table.finish, anchored] using auditDone
  exact Bool.noConfusion ((List.all_eq_true.mp yes w mem).symm.trans no)

end FiveSeedForest

#print axioms FiveSeedForest.required31_case_false
