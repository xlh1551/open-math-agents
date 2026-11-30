import FiveSourceConservation
import FiveBinaryPaidLeafDensity
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog Finset
set_option maxHeartbeats 3800000

def smallHeads (U : Finset ℕ) := U.filter fun q => ∀r∈U,¬q∣r+1

theorem small_forest_tail {n F b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 3≤b) (bo : Odd b) :
    let T:=forest (ordinary n S) F
    let U:=T.filter (fun r => r<2^b)
    let R:=T\U
    1-1/abundance R ≤ 16/(21*(2:ℚ)^b)+2*((smallHeads U).card+oddCost S R:ℚ)/((2:ℚ)^b-1) := by
  classical
  intro T U R
  let L:=terminals R
  let old:=L.filter (fun r => r∈terminals T)
  let changes:=L.filter (fun r => r∉terminals T)
  let paid:=old.filter (fun r => 0<oddCost S {r})
  let pure:=old.filter (fun r => ¬0<oddCost S {r})
  have inT : R⊆T:=sdiff_subset
  have inR : L⊆R:=filter_subset _ _
  have om {r : ℕ} (m : r∈T) : r∈ordinary n S:=(mem_filter.mp m).1
  have pr {r : ℕ} (m : r∈T) : r.Prime:=Nat.prime_of_mem_primeFactors (mem_filter.mp (om m)).1
  have above {r : ℕ} (m : r∈R) : 2^b≤r := by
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
  have ch : changes.card≤(smallHeads U).card := by
    rw [←card_image_of_injOn inj]
    exact card_le_card (fun q m => by obtain ⟨r,rm,rfl⟩:=mem_image.mp m;exact (spec _ rm).1)
  have ps : paid⊆R := (filter_subset _ _).trans ((filter_subset _ _).trans inR)
  have pc : paid.card≤oddCost S R := by
    rw [cost_by_vertex S R,←Nat.mul_one paid.card,←sum_const_nat (s:=paid) (f:=fun _ : ℕ => 1) (fun _ _ => rfl)]
    apply (sum_le_sum (g:=fun r => oddCost S {r}) (fun r m => (mem_filter.mp m).2)).trans
    exact sum_le_sum_of_subset_of_nonneg ps (fun _ _ _ => Nat.zero_le _)
  have forms (r : ℕ) (m : r∈pure) : ∃v : ℕ,b<v ∧ Odd v ∧ r+1=2^v := by
    obtain ⟨oldM,free⟩:=mem_filter.mp m
    obtain ⟨leaf,whole⟩:=mem_filter.mp oldM
    have z : oddCost S {r}≤0 := by omega
    have one : oddPrice S {r}=1 := by simpa only [priceWords,mem_singleton] using price_in_words D z
    let v:=(r+1).factorization 2
    have eq : r+1=2^v:=by simpa only [one,mul_one] using terminal_payment D whole
    have hi:=above (inR leaf)
    have bv : b<v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
    have rp : (2^v-1).Prime := by rw [←eq,Nat.add_sub_cancel];exact pr (inT (inR leaf))
    exact ⟨v,bv,((Nat.prime_of_pow_sub_one_prime (by omega : v≠1) rp).2).odd_of_ne_two (by omega),eq⟩
  have pureMass:=odd_leaf_series big bo forms
  have cap (J : Finset ℕ) (sub : J⊆R) (k : ℕ) (card : J.card≤k) :
      (∑r∈J,weight r)≤(k:ℚ)/((2:ℚ)^b-1) := by
    have pw : 1<(2:ℚ)^b:=one_lt_pow₀ (by norm_num) (by omega)
    calc _ ≤ ∑_r∈J,1/((2:ℚ)^b-1) := by
          apply sum_le_sum
          intro r m
          have bound : (2:ℚ)^b≤r := by exact_mod_cast above (sub m)
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
         _ = (J.card:ℚ)/((2:ℚ)^b-1) := by simp [div_eq_mul_inv]
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast card) (by linarith)
  have cw:=cap changes ((filter_subset _ _).trans inR) _ ch
  have pW:=cap paid ps _ pc
  have pU : (∑r∈pure,weight r)≤8/(21*(2:ℚ)^b) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have split1 : (∑r∈old,weight r)+(∑r∈changes,weight r)=∑r∈L,weight r := sum_filter_add_sum_filter_not L _ _
  have split2 : (∑r∈paid,weight r)+(∑r∈pure,weight r)=∑r∈old,weight r := sum_filter_add_sum_filter_not old _ _
  have whole:=forest_weight_le D (T:=R) (fun _ m => om (inT m))
  change (∑r∈R,weight r)≤2*∑r∈L,weight r at whole
  rw [←split1,←split2] at whole
  have defic:=deficit_by_weight R (fun _ m => (pr (inT m)).one_lt)
  calc _ ≤ 2*((oddCost S R:ℚ)/((2:ℚ)^b-1)+8/(21*(2:ℚ)^b)+((smallHeads U).card:ℚ)/((2:ℚ)^b-1)) :=
        defic.trans (whole.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add pW pU) cw) (by norm_num)))
       _ = _ := by ring
end FiveSeedForest
#print axioms FiveSeedForest.small_forest_tail
