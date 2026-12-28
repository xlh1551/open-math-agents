import Kerria53Cost

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n p q j k h R : ℕ} {S X : Finset ℕ} {b : Bool}

/-- Once the least unselected prime p is fixed, every ordinary child
needed for its shift must already be selected. The removed pair cannot
supply a child because 61 and 11 have already used their shifts. -/
theorem kdn_child (D : Data n S) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (pm : p ∈ kdnOutside n S b \ X)
    (least : ∀ z ∈ kdnOutside n S b \ X, p ≤ z)
    (pr : q.Prime) (ne : q ≠ 2) (out : q ∉ S) (dv : q ∣ p+1) :
    q ∈ X ∧ q < p := by
  obtain ⟨plain, skip⟩ := mem_sdiff.mp (mem_sdiff.mp pm).1
  obtain ⟨po, away⟩ := mem_sdiff.mp plain
  obtain ⟨xp, _, mp⟩ := crl_plain D po away
  have hit : q ∣ crdPower n p+1 := by rwa [xp]
  have qo := ctn_force D pr ne po hit
  have mq := (crl_plain D qo out).2.2
  have lt : q < p := by
    have up := Nat.le_of_dvd (Nat.succ_pos _) dv
    have diff : q ≠ p := by
      rintro rfl
      exact pr.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp dv)
    omega
  have unique (s : ℕ) (sm : s ∈ crdOutside n S) (second : q ∣ crdPower n s+1) : p = s := by
    by_contra diff
    exact separated D (mem_sdiff.mp po).1 (mem_sdiff.mp sm).1 diff pr ne out
      (by rwa [Nat.add_comm 1]) (by rwa [Nat.add_comm 1])
  have kept : q ∉ clvDrop b := by
    unfold clvDrop
    split_ifs with on
    · obtain ⟨first, mid, _, x61, _⟩ := ctn_chain D (hb.mp on)
      intro m
      rcases mem_insert.mp m with eq|last
      · have eqp := unique 61 mid (by rw [eq, x61]; decide)
        exact skip (by rw [eqp, on]; decide)
      have eq := mem_singleton.mp last
      have eqp := unique 11 first (by rw [eq, crdPower, ha.mp on]; decide)
      exact away (by rw [eqp]; rcases D.shape with e|e <;> rw [e] <;> decide)
    exact notMem_empty _
  have qm : q ∈ kdnOutside n S b := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨qo, out⟩, kept⟩
  exact ⟨Classical.byContradiction fun miss => lt.not_ge (least q (mem_sdiff.mpr ⟨qm, miss⟩)), lt⟩

theorem kdn_linear (p j : ℕ) :
    1 - (j:ℚ)/(p+1) ≤ ((p:ℚ)/(p+1))^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    field_simp
    linarith only [Nat.cast_nonneg (α:=ℚ) j]

theorem kdn_weak (pos : 0 < R) (j : ℕ) :
    ((R:ℚ)-j)/R ≤ ((R:ℚ)/(R+1))^j := by
  apply le_trans _ (kdn_linear R j)
  rw [sub_div, div_self (by positivity : (R:ℚ) ≠ 0)]
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith : (R:ℚ) ≤ R+1)) _

theorem kdn_endpoint {r A y : ℚ} {c l : ℕ} (nn : 0 ≤ r) (yp : 0 ≤ y)
    (low : y ≤ ((R:ℚ)/(R+1))^l)
    (price : r * (((p:ℚ)/(p+1))^c * ((R:ℚ)/(R+1))^l) ≤ A) :
    ((p:ℚ)+1)*(r*y-A) ≤ c*r*y := by
  have bound : r*y*(1-(c:ℚ)/(p+1)) ≤ A := calc
    _ ≤ r*y*((p:ℚ)/(p+1))^c :=
      mul_le_mul_of_nonneg_left (kdn_linear p c) (mul_nonneg nn yp)
    _ ≤ r*((R:ℚ)/(R+1))^l*((p:ℚ)/(p+1))^c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low nn) (by positivity)
    _ = r*(((p:ℚ)/(p+1))^c*((R:ℚ)/(R+1))^l) := by ring
    _ ≤ _ := price
  field_simp at bound
  linarith only [bound]

/-- Exact and linearized inequalities for the next ordinary prime.
The first two bounds need no relaxation of the prices at R. -/
def kdnGap (p R j k : ℕ) (r U : ℚ) : Prop :=
  let c := j-(k+1)
  let A := U * (1+1/2^500)
  let y := ((R:ℚ)/(R+1))^(k+1)
  U < (r-U)*p ∧ ((p:ℚ)+1)*(r*y-A) ≤ c*r*y ∧
    ((p:ℚ)+1)*(r*(R-(k+1:ℚ))-A*R) ≤ c*r*(R-(k+1:ℚ))

theorem kdn_endpoints {r U : ℚ} (nn : 0 ≤ r) (rp : 0 < R) (kr : k < R)
    (strict : U < r*((p:ℚ)/(p+1)))
    (price : r * (((p:ℚ)/(p+1))^(j-(k+1)) * ((R:ℚ)/(R+1))^(k+1)) ≤ U*(1+1/2^500)) :
    kdnGap p R j k r U := by
  have kp : (k+1:ℚ) ≤ R := by exact_mod_cast (show k+1 ≤ R from kr)
  have pos : 0 ≤ ((R:ℚ)-(k+1:ℚ))/R := div_nonneg (sub_nonneg.mpr kp) (by positivity)
  have low := kdn_weak rp (k+1)
  rw [Nat.cast_add, Nat.cast_one] at low
  have weak := kdn_endpoint nn pos low price
  have exactBound := kdn_endpoint nn (by positivity) le_rfl price
  refine ⟨?_, exactBound, ?_⟩
  · rw [←mul_div_assoc, lt_div_iff₀ (by positivity)] at strict
    linarith only [strict]
  generalize U * (1+1/2^500) = A at weak ⊢
  field_simp at weak
  linarith only [weak]

/-- The residual budget j, the reduced denominator and the ratio gap
force a specific next step. All odd prime factors of the new shift come
from the repeated support or the previously selected ordinary primes. -/
theorem kdn_gap (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (ha : b = true ↔ n.factorization 11 = 2)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) (sub : X ⊆ kdnOutside n S b)
    (room : kdnM n S ≤ (∑ q ∈ X, branchCost q) + (if b then 6 else 0) + 5 + j)
    (rp : 0 < R) (cap : (kdnU n S b / arnRatio X).den * R^(j-k) ≤ 2^h)
    (fit : kdnFits h k)
    (gap : kdnU n S b * (1+1/2^500) * R < arnRatio X * ((R:ℚ)-j)) :
    ∃ p ∈ kdnOutside n S b \ X, (∀ q ∈ kdnOutside n S b \ X, p ≤ q) ∧ p < R ∧
      p.Prime ∧ p%6 = 1 ∧ 1 ≤ branchCost p ∧ branchCost p + (k+1) ≤ j ∧
      (p+1).primeFactors ⊆ insert 2 (S ∪ X) ∧ kdnGap p R j k (arnRatio X) (kdnU n S b) := by
  let P := kdnOutside n S b \ X
  let W := P.filter fun q => R ≤ q
  let U := kdnU n S b
  let r := arnRatio X
  let A := U*(1+1/2^500)
  have budget := kdn_budget D hb sub
  have count : P.card ≤ j := by unfold P; omega
  have many : k < W.card := kdn_large D large shape ha hb sub count rp cap fit
  have total : W.card ≤ P.card := card_le_card (filter_subset _ _)
  obtain ⟨p, pm, least⟩ := P.exists_min_image id (card_pos.mp (show 0 < P.card by omega))
  have below : ∀ q ∈ P, p ≤ q := least
  have up : 0 < U := kdn_positive D b
  obtain ⟨strict, full⟩ := kdn_interval D large ha hb sub
  have rpos : 0 < r := up.trans strict
  have high : A * R < r * ((R:ℚ)-j) := gap
  have Rpos : 0 < (R:ℚ) := by exact_mod_cast rp
  have forced : A < r * (((R:ℚ)-j)/R) := by
    rw [←mul_div_assoc, lt_div_iff₀ Rpos]
    exact high
  have jr : j < R := by
    have ap : 0 < A := by unfold A; positivity
    by_contra! bad
    have le : (R:ℚ) ≤ j := by exact_mod_cast bad
    exact (mul_pos ap Rpos).not_ge (high.le.trans
      (mul_nonpos_of_nonneg_of_nonpos rpos.le (sub_nonpos.mpr le)))
  have small : p < R := by
    by_contra! big
    have price : ((R:ℚ)/(R+1))^j ≤ arnRatio P :=
      ecp_coarse count (fun q qm => big.trans (below q qm))
    exact forced.not_ge ((mul_le_mul_of_nonneg_left ((kdn_weak rp j).trans price) rpos.le).trans full)
  obtain ⟨m, miss⟩ := mem_sdiff.mp pm
  obtain ⟨po, away⟩ := mem_sdiff.mp (mem_sdiff.mp m).1
  obtain ⟨_, pr, res⟩ := crl_plain D po away
  have one : 1 ≤ branchCost p := by
    apply (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp
    rw [pow_one]
    omega
  have next : insert p X ⊆ kdnOutside n S b := insert_subset m sub
  have avail : W ⊆ kdnOutside n S b \ insert p X := by
    intro q qm
    obtain ⟨here, big⟩ := mem_filter.mp qm
    obtain ⟨outside, skip⟩ := mem_sdiff.mp here
    exact mem_sdiff.mpr ⟨outside, fun h =>
      (mem_insert.mp h).elim (fun e => small.not_ge (e ▸ big)) skip⟩
  have cost : branchCost p + (k+1) ≤ j := by
    have paid := kdn_budget D hb next
    rw [sum_insert miss] at paid
    have le := card_le_card avail
    omega
  refine ⟨p, pm, below, small, pr, res, one, cost, ?_, ?_⟩
  · intro q qm
    by_cases a : q = 2
    · exact mem_insert.mpr (Or.inl a)
    apply mem_insert_of_mem
    by_cases sm : q ∈ S
    · exact mem_union.mpr (Or.inl sm)
    have child := kdn_child D ha hb pm below (Nat.prime_of_mem_primeFactors qm) a sm
      (Nat.dvd_of_mem_primeFactors qm)
    exact mem_union.mpr (Or.inr child.1)
  have start : U < r * ((p:ℚ)/(p+1)) := by
    have val := (kdn_interval D large ha hb next).1
    rw [arnRatio, prod_insert miss, mul_comm] at val
    exact val
  have price := (kdn_floor count below many).2
  exact kdn_endpoints rpos.le rp (by omega) start ((mul_le_mul_of_nonneg_left price rpos.le).trans full)

#print axioms kdn_child
#print axioms kdn_linear
#print axioms kdn_weak
#print axioms kdn_endpoint
#print axioms kdn_endpoints
#print axioms kdn_gap

end FiveSeedForest
