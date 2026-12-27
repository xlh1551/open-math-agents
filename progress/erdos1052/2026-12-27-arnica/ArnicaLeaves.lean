import ArmeriaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


-- From FiveBinaryForestLeaves, FiveBinaryLeafSeries and FiveBinaryForestDensity.
-- Give the local lemmas fresh names for individual proof audits.
noncomputable def arn_terminals (T : Finset ℕ) : Finset ℕ := T.filter fun r => ∀q∈T,¬q∣r+1
def arn_weight (r : ℕ) : ℚ := 1/((r:ℚ)-1)

theorem arn_shifted_dvd {n r q : ℕ} {S : Finset ℕ} (D : Data n S)
    (rm : r∈ordinary n S) (dvd : q∣r+1) : q∣1+r^n.factorization r := by
  obtain ⟨m,r2,rs⟩:=mem_filter.mp rm
  simpa only [simple D (Nat.prime_of_mem_primeFactors m) r2 (Nat.dvd_of_mem_primeFactors m) rs,pow_one,Nat.add_comm 1] using dvd

theorem arn_terminals_are_mersenne {n F : ℕ} {S : Finset ℕ} (D : Data n S)
    (unpaid : ∀s∈S,charge (forest (ordinary n S) F) s=0) {r : ℕ}
    (leaf : r∈arn_terminals (forest (ordinary n S) F)) :
    r+1=2^((r+1).factorization 2) := by
  classical
  let P:=ordinary n S
  let T:=forest P F
  have sub : T⊆P:=filter_subset _ _
  obtain ⟨rm,no⟩:=mem_filter.mp leaf
  obtain ⟨mem,r2,rs⟩:=mem_filter.mp (sub rm)
  have rp:=Nat.prime_of_mem_primeFactors mem
  have re:=even_iff_two_dvd.mp (rp.odd_of_ne_two r2).add_one
  have one : (r+1).primeFactors={2} := by
    ext u
    constructor
    · intro um
      obtain ⟨up,ud,_⟩:=Nat.mem_primeFactors.mp um
      apply mem_singleton.mpr
      by_contra ne
      have us : u∉S := by
        intro hit
        have dm:=ud.trans (dvd_prod_of_mem (fun z : ℕ => z+1) rm)
        have nz : shiftProduct T≠0 := (prod_pos fun x (_ : x∈T) => Nat.succ_pos x).ne'
        exact (up.factorization_pos_of_dvd nz dm).ne' (unpaid u hit)
      have un:=ordinary_successor D rp r2 rs (Nat.dvd_of_mem_primeFactors mem) up ne ud
      have uo : u∈P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨up,un,D.perfect.2.ne'⟩,ne,us⟩
      obtain ⟨_,x,xm,xd,path⟩:=mem_filter.mp rm
      exact no u (mem_filter.mpr ⟨uo,x,xm,xd,path.tail ⟨sub rm,uo,ud⟩⟩) ud
    · rintro m
      rw [mem_singleton.mp m]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,re,Nat.succ_ne_zero r⟩
  have idn:=Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero r)
  rwa [one,prod_singleton] at idn

/-- Each nonterminal can choose an ordinary child. Distinct parents have different
chosen children, and the child's weight is at least twice the parent's weight. -/
theorem arn_forest_weight_le {n : ℕ} {S T : Finset ℕ} (D : Data n S) (sub : T⊆ordinary n S) :
    (∑r∈T,arn_weight r)≤2*∑r∈arn_terminals T,arn_weight r := by
  classical
  let L:=arn_terminals T
  let U:=T\L
  have leaves : L⊆T := filter_subset _ _
  have existsChild : ∀r∈U,∃q∈T,q∣r+1 := by
    intro r rm
    obtain ⟨rt,abs⟩:=mem_sdiff.mp rm
    by_contra! no
    exact abs (mem_filter.mpr ⟨rt,no⟩)
  let child (r : ℕ) := if h : r∈U then (existsChild r h).choose else 0
  have spec (r : ℕ) (m : r∈U) : child r∈T ∧ child r∣r+1 := by
    simpa only [child,dif_pos m] using (existsChild r m).choose_spec
  have inj : Set.InjOn child ↑U := by
    intro r rm s sm eqc
    by_contra ne
    have q:=spec r rm
    have z:=spec s sm
    rw [←eqc] at z
    obtain ⟨qm,q2,qs⟩:=mem_filter.mp (sub q.1)
    have rr:=sub (mem_sdiff.mp rm).1
    have ss:=sub (mem_sdiff.mp sm).1
    exact separated D (mem_filter.mp rr).1 (mem_filter.mp ss).1 ne
      (Nat.prime_of_mem_primeFactors qm) q2 qs (arn_shifted_dvd D rr q.2) (arn_shifted_dvd D ss z.2)
  have localWeight (r : ℕ) (m : r∈U) : 2*arn_weight r≤arn_weight (child r) := by
    obtain ⟨qm,qd⟩:=spec r m
    obtain ⟨qp',q2,_⟩:=mem_filter.mp (sub qm)
    obtain ⟨rp',r2,_⟩:=mem_filter.mp (sub (mem_sdiff.mp m).1)
    have qp:=Nat.prime_of_mem_primeFactors qp'
    have rp:=Nat.prime_of_mem_primeFactors rp'
    have dvd:=(Nat.coprime_two_left.mpr (qp.odd_of_ne_two q2)).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (rp.odd_of_ne_two r2).add_one) qd
    have size:=Nat.le_of_dvd (Nat.succ_pos r) dvd
    have hq : (1:ℚ)<child r := by exact_mod_cast qp.one_lt
    have hr : (1:ℚ)<r := by exact_mod_cast rp.one_lt
    have h : 2*(child r:ℚ)≤r+1 := by exact_mod_cast size
    unfold arn_weight
    field_simp [show 0<(r:ℚ)-1 by linarith,show 0<(child r:ℚ)-1 by linarith]
    linarith
  have imageSub : U.image child⊆T := by
    intro q m
    obtain ⟨r,rm,rfl⟩:=mem_image.mp m
    exact (spec r rm).1
  have pos (r : ℕ) (m : r∈T) : 0≤arn_weight r := by
    have greater : (1:ℚ)<r := by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp (sub m)).1).one_lt
    exact div_nonneg (by norm_num) (by linarith)
  have est : 2*(∑r∈U,arn_weight r)≤∑q∈T,arn_weight q := calc
    _ = ∑r∈U,2*arn_weight r := mul_sum ..
    _ ≤ ∑r∈U,arn_weight (child r) := sum_le_sum localWeight
    _ = ∑q∈U.image child,arn_weight q := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg imageSub (fun r m _ => pos r m)
  have split : (∑r∈U,arn_weight r)+(∑r∈L,arn_weight r)=∑r∈T,arn_weight r := sum_sdiff leaves
  change _≤2*∑r∈L,arn_weight r
  linarith

theorem arn_geo_cap (N : ℕ) :
    3*(∑i∈range N,(1/4:ℚ)^i)+4*(1/4:ℚ)^N=4 := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [sum_range_succ,pow_succ]; linarith

theorem arn_odd_leaf_series {L : Finset ℕ} {b : ℕ} (base : 3≤b) (odd : Odd b)
    (forms : ∀r∈L,∃v : ℕ,b<v ∧ Odd v ∧ r+1=2^v) :
    21*(2:ℚ)^b*(∑r∈L,arn_weight r)≤8 := by
  classical
  have indexed (r : ℕ) (rm : r∈L) : ∃j : ℕ,r+1=2^(b+2+2*j) := by
    obtain ⟨v,hi,vo,form⟩:=forms r rm
    obtain ⟨a,ha⟩:=odd
    obtain ⟨c,hc⟩:=vo
    exact ⟨c-a-1,by rw [form];congr 1;omega⟩
  let idx (r : ℕ) := if h : r∈L then (indexed r h).choose else 0
  have spec (r : ℕ) (m : r∈L) : r+1=2^(b+2+2*idx r) := by
    simpa only [idx,dif_pos m] using (indexed r m).choose_spec
  have inj : Set.InjOn idx ↑L := by
    intro r rm s sm eq
    have a:=spec r rm
    rw [eq,←spec s sm] at a
    omega
  have estimate (r : ℕ) (m : r∈L) : 7*(2:ℚ)^b*arn_weight r≤2*(1/4:ℚ)^(idx r) := by
    let j:=idx r
    have fact : (r:ℚ)+1=(2:ℚ)^b*4*4^j := by
      have h:=spec r m
      rw [pow_add,pow_add,pow_mul] at h
      norm_num at h
      exact_mod_cast h
    have big : (8:ℚ)≤(2:ℚ)^b := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) base)
    have four : (1:ℚ)≤4^j := one_le_pow₀ (by norm_num)
    have size : (8:ℚ)≤2^b*4^j := le_trans big (le_mul_of_one_le_right (by positivity) four)
    have den : (0:ℚ)<r-1 := by nlinarith only [fact,size]
    change 7*(2:ℚ)^b*(1/((r:ℚ)-1))≤2*(1/4:ℚ)^j
    rw [div_pow,one_pow]
    field_simp [den,show (0:ℚ)<4^j by positivity]
    nlinarith only [fact,size]
  let I:=L.image idx
  have toRange : I⊆range (I.sup id+1) := fun i m => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) m))
  have bounded : (∑r∈L,(1/4:ℚ)^(idx r))≤∑j∈range (I.sup id+1),(1/4:ℚ)^j := by
    rw [←sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg toRange (fun _ _ _ => by positivity)
  have upper:=arn_geo_cap (I.sup id+1)
  have tail : (0:ℚ)≤(1/4:ℚ)^(I.sup id+1) := by positivity
  have weighted:=sum_le_sum estimate
  rw [←mul_sum,←mul_sum] at weighted
  linarith

theorem arn_deficit (T : Finset ℕ) (pr : ∀r∈T,1<r) :
    1-(∏r∈T,(r:ℚ)/(r+1))≤∑r∈T,arn_weight r := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert u T ne ih =>
    have hu : (1:ℚ)<u := by exact_mod_cast pr u (mem_insert_self ..)
    have old:=ih (fun r rm => pr r (mem_insert_of_mem rm))
    have atMost : (∏r∈T,(r:ℚ)/(r+1))≤1 := by
      exact prod_le_one (fun r _ => by positivity) (fun r _ => (div_le_one (by positivity)).mpr (by linarith))
    have drop : (1-(u:ℚ)/(u+1))*(∏r∈T,(r:ℚ)/(r+1))≤arn_weight u := by
      have pos : 0≤1-(u:ℚ)/(u+1) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
      calc _ ≤ (1-(u:ℚ)/(u+1))*1 := mul_le_mul_of_nonneg_left atMost pos
           _ ≤ arn_weight u := by
             unfold arn_weight
             field_simp [show 0<(u:ℚ)-1 by linarith,show 0<(u:ℚ)+1 by positivity]
             nlinarith
    rw [prod_insert ne,sum_insert ne]
    linarith

#print axioms arn_shifted_dvd
#print axioms arn_terminals_are_mersenne
#print axioms arn_forest_weight_le
#print axioms arn_geo_cap
#print axioms arn_odd_leaf_series
#print axioms arn_deficit

end FiveSeedForest
