import AubrietaWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {p q r b : ℕ} {S T W L : Finset ℕ}

noncomputable def aubBare (S T W : Finset ℕ) :=
  (arn_terminals W).filter fun q => oddCost S {q}=0 ∧ ∀ r∈T,¬r∣q+1

theorem aub_form (m : T∈ascCandidates S p) (sub : W⊆T) (h : q∈aubBare S T W) :
    ∃ v : ℕ,Odd v ∧ q+1=2^v := by
  obtain ⟨term,zero,no⟩ := mem_filter.mp h
  have qm := sub (mem_filter.mp term).1
  obtain ⟨_,_,res,_⟩ := aub_spec m qm
  have only : (q+1).primeFactors⊆({2} : Finset ℕ) := by
    intro r rm
    obtain ⟨rp,dv,_⟩ := Nat.mem_primeFactors.mp rm
    apply mem_singleton.mpr
    by_contra ne
    exact no r (aub_child m qm zero rp ne dv) dv
  let v := (q+1).factorization 2
  have rv : q+1=2^v := calc
    _ = ∏ r∈(q+1).primeFactors,r^(q+1).factorization r :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
    _ = ∏ r∈({2} : Finset ℕ),r^(q+1).factorization r := by
      apply prod_subset only
      intro r _ out
      have z : (q+1).factorization r=0 := by
        by_contra nz
        exact out (by simpa only [←Nat.support_factorization,Finsupp.mem_support_iff] using nz)
      rw [z,pow_zero]
    _ = 2^v := by rw [prod_singleton]
  have odd : Odd v := by
    apply Nat.odd_iff.mpr
    by_contra bad
    have even : v=2*(v/2) := by omega
    have same := (show Nat.ModEq 3 (2^2) 1 by decide).pow (v/2)
    rw [←pow_mul,←even,one_pow,←rv] at same
    change (q+1)%3=1 at same
    omega
  exact ⟨v,odd,rv⟩

-- With the multiplicative weight, the series from ArnicaLeaves uses
-- the exact reciprocal of a power of two, even at b=1.
theorem aub_series (odd : Odd b)
    (forms : ∀ r∈L,∃ v : ℕ,b<v ∧ Odd v ∧ r+1=2^v) :
    (∑ r∈L,(1:ℚ)/(r+1))≤1/(3*(2:ℚ)^b) := by
  have indexed (r : ℕ) (rm : r∈L) : ∃j : ℕ,r+1=2^(b+2+2*j) := by
    obtain ⟨v,hi,vo,form⟩ := forms r rm
    obtain ⟨a,ha⟩ := odd
    obtain ⟨c,hc⟩ := vo
    exact ⟨c-a-1,by rw [form];congr 1;omega⟩
  let idx (r : ℕ) := if h : r∈L then (indexed r h).choose else 0
  have spec (r : ℕ) (h : r∈L) : r+1=2^(b+2+2*idx r) := by
    simpa only [idx,dif_pos h] using (indexed r h).choose_spec
  have inj : Set.InjOn idx ↑L := by
    intro r rm s sm eq
    have a := spec r rm
    rw [eq,←spec s sm] at a
    omega
  have estimate (r : ℕ) (h : r∈L) :
      (2:ℚ)^b*4*(1/(r+1))=(1/4:ℚ)^(idx r) := by
    have fact : (r:ℚ)+1=(2:ℚ)^b*4*4^(idx r) := by
      have ht := spec r h
      rw [pow_add,pow_add,pow_mul] at ht
      norm_num at ht
      exact_mod_cast ht
    rw [fact,div_pow,one_pow]
    field_simp
  let I := L.image idx
  have toRange : I⊆range (I.sup id+1) :=
    fun i h => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) h))
  have bounded : (∑r∈L,(1/4:ℚ)^(idx r))≤∑j∈range (I.sup id+1),(1/4:ℚ)^j := by
    rw [←sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg toRange (fun _ _ _ => by positivity)
  have upper := arn_geo_cap (I.sup id+1)
  have tail : (0:ℚ)≤(1/4:ℚ)^(I.sup id+1) := by positivity
  have eq := sum_congr rfl estimate
  rw [←mul_sum] at eq
  rw [le_div_iff₀ (by positivity)]
  linarith only [bounded,upper,tail,eq]

theorem aub_bare (m : T∈ascCandidates S p) (sub : W⊆T)
    (odd : Odd b) (floor : ∀ q∈W,2^b≤q) :
    (∑ q∈aubBare S T W,(1:ℚ)/(q+1))≤1/(3*(2:ℚ)^b) := by
  apply aub_series odd
  intro q h
  obtain ⟨v,ov,eq⟩ := aub_form m sub h
  have := floor q (mem_filter.mp (mem_filter.mp h).1).1
  exact ⟨v,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega),ov,eq⟩

#print axioms aub_form
#print axioms aub_series
#print axioms aub_bare

end FiveSeedForest
