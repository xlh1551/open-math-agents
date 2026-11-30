import FiveSourceWeightedSmallCut
import FivePrice361PaidTailFloor

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog Finset
set_option maxHeartbeats 3800000

/-- The price-361 enclosure combines a per-child weight bound with the
sharper allowance for paid terminal primes and the Mersenne envelope. -/
theorem price361_tail_weighted {n F e : ℕ} {S : Finset ℕ} (D : Data n S)
    (price : oddPrice S (forest (ordinary n S) F)=361) (ec : e≤2) (W : ℕ → ℚ) :
    let T:=forest (ordinary n S) F
    let U:=T.filter (fun r => r<131072)
    let R:=T\U
    oddCost S R≤e →
    (∀q∈smallHeads U,0≤W q) →
    (∀r∈terminals R,∀q∈smallHeads U,q∣r+1 → weight r≤W q) →
    1-1/abundance R ≤
      2*(price361PaidAllowance e+(1/524286+8/(21*(2:ℚ)^21))+∑q∈smallHeads U,W q) := by
  classical
  intro T U R budget nonneg allowance
  let L:=terminals R
  let old:=L.filter (fun r => r∈terminals T)
  let changes:=L.filter (fun r => r∉terminals T)
  let paid:=old.filter (fun r => 0<oddCost S {r})
  let pure:=old.filter (fun r => ¬0<oddCost S {r})
  have inT : R⊆T:=sdiff_subset
  have inR : L⊆R:=filter_subset _ _
  have om {r : ℕ} (m : r∈T) : r∈ordinary n S:=(mem_filter.mp m).1
  have pr {r : ℕ} (m : r∈T) : r.Prime:=Nat.prime_of_mem_primeFactors (mem_filter.mp (om m)).1
  have above {r : ℕ} (m : r∈R) : 2^17≤r := by
    obtain ⟨rt,away⟩:=mem_sdiff.mp m
    by_contra! small
    exact away (mem_filter.mpr ⟨rt,small⟩)
  have unique {q r s : ℕ} (qm : q∈T) (rm : r∈T) (sm : s∈T) (qr : q∣r+1) (qs : q∣s+1) : r=s := by
    by_contra ne
    obtain ⟨m,q2,abs⟩:=mem_filter.mp (om qm)
    exact separated D (mem_filter.mp (om rm)).1 (mem_filter.mp (om sm)).1 ne (pr qm) q2 abs
      (show q∣sourceFactor n r by rwa [ordinary_factor D (om rm)]) (show q∣sourceFactor n s by rwa [ordinary_factor D (om sm)])
  have child (r : ℕ) (m : r∈changes) : ∃q∈smallHeads U,q∣r+1 := by
    obtain ⟨leaf,changed⟩:=mem_filter.mp m
    obtain ⟨rm,empty⟩:=mem_filter.mp leaf
    have existsQ : ∃q∈T,q∣r+1 := by
      by_contra! none
      exact changed (mem_filter.mpr ⟨inT rm,none⟩)
    obtain ⟨q,qt,qr⟩:=existsQ
    have qu : q∈U := by by_contra bad;exact empty q (mem_sdiff.mpr ⟨qt,bad⟩) qr
    refine ⟨q,mem_filter.mpr ⟨qu,?_⟩,qr⟩
    intro s su edge
    have eq:=unique qt (inT rm) (mem_filter.mp su).1 qr edge
    exact (mem_sdiff.mp rm).2 (eq ▸ su)
  let f (r : ℕ):=if m:r∈changes then (child r m).choose else 0
  have spec (r : ℕ) (m : r∈changes) : f r∈smallHeads U ∧ f r∣r+1 := by
    simpa only [f,dif_pos m] using (child r m).choose_spec
  have inj : Set.InjOn f ↑changes := by
    intro r rm s sm eq
    have a:=spec r rm
    have z:=spec s sm
    exact unique (mem_filter.mp (mem_filter.mp a.1).1).1 (inT (inR (mem_filter.mp rm).1))
      (inT (inR (mem_filter.mp sm).1)) a.2 (eq ▸ z.2)
  have ps : paid⊆R := (filter_subset _ _).trans ((filter_subset _ _).trans inR)
  have forms (r : ℕ) (m : r∈pure) : ∃v : ℕ,17<v ∧ Odd v ∧ r+1=2^v := by
    obtain ⟨oldM,free⟩:=mem_filter.mp m
    obtain ⟨leaf,whole⟩:=mem_filter.mp oldM
    have z : oddCost S {r}≤0 := by omega
    have one : oddPrice S {r}=1 := by simpa only [priceWords,mem_singleton] using price_in_words D z
    let v:=(r+1).factorization 2
    have eq : r+1=2^v:=by simpa only [one,mul_one] using terminal_payment D whole
    have hi:=above (inR leaf)
    have bv : 17<v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
    have rp : (2^v-1).Prime := by rw [←eq,Nat.add_sub_cancel];exact pr (inT (inR leaf))
    exact ⟨v,bv,((Nat.prime_of_pow_sub_one_prime (by omega : v≠1) rp).2).odd_of_ne_two (by omega),eq⟩
  have oldPaid : paid⊆terminals T := fun r rm => (mem_filter.mp (mem_filter.mp rm).1).2
  have paidAbove : ∀r∈paid,131072≤r := fun r rm => above (ps rm)
  have paidCost : ∀r∈paid,0<oddCost S {r} := fun r rm => (mem_filter.mp rm).2
  have budgetPaid : (∑r∈paid,oddCost S {r})≤e := by
    rw [cost_by_vertex] at budget
    exact (sum_le_sum_of_subset_of_nonneg ps (fun _ _ _ => Nat.zero_le _)).trans budget
  have pW := price361_paid_terminals_weight D price ec oldPaid paidAbove paidCost budgetPaid
  have cw : (∑r∈changes,weight r)≤∑q∈smallHeads U,W q := calc
    _ ≤ ∑r∈changes,W (f r) := sum_le_sum fun r rm =>
      allowance r (mem_filter.mp rm).1 (f r) (spec r rm).1 (spec r rm).2
    _ = ∑q∈changes.image f,W q := (sum_image inj).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q qm
        obtain ⟨r,rm,rfl⟩ := mem_image.mp qm
        exact (spec r rm).1
      · exact fun q qm _ => nonneg q qm
  have pU : (∑r∈pure,weight r)≤1/524286 + 8/(21*(2:ℚ)^21) :=
    mersenne_weight_above_17 fun r rm =>
      ⟨pr (inT (inR (mem_filter.mp (mem_filter.mp rm).1).1)), forms r rm⟩
  have split1 : (∑r∈old,weight r)+(∑r∈changes,weight r)=∑r∈L,weight r := sum_filter_add_sum_filter_not L _ _
  have split2 : (∑r∈paid,weight r)+(∑r∈pure,weight r)=∑r∈old,weight r := sum_filter_add_sum_filter_not old _ _
  have whole:=forest_weight_le D (T:=R) (fun _ m => om (inT m))
  change (∑r∈R,weight r)≤2*∑r∈L,weight r at whole
  rw [←split1,←split2] at whole
  have defic:=deficit_by_weight R (fun _ m => (pr (inT m)).one_lt)
  exact defic.trans (whole.trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add pW pU) cw) (by norm_num)))
end FiveSeedForest

#print axioms FiveSeedForest.price361_tail_weighted
