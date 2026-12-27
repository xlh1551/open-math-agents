import AubrietaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {p b j C : ℕ} {S T : Finset ℕ}

-- The divisor from FiveSuccessorTransferIndices110 also works for the
-- purely local test. Primality of the divisor is unnecessary.
theorem aur_no271 (m : T∈ascCandidates S p) : p≠271 := by
  rintro rfl
  let v : ℕ := 115417966565804897
  have free : ∀ s∈insert 2 S,¬s∣v := by
    rcases (asc_mem.mp m).2.1 with h|h <;> rw [h] <;> unfold v <;> decide +kernel
  have dv : v∣arnU 271 := by unfold v arnU;decide +kernel
  exact asc_reject_divisor m (d:=v) (by unfold v;decide) free (dvd_mul_of_dvd_left dv _)

theorem aur_no1627 (m : T∈ascCandidates S p) (hit : 1627∣arnU p) : False := by
  have out : 1627∉insert 2 S := by
    rcases (asc_mem.mp m).2.1 with h|h <;> rw [h] <;> decide
  have rm := asc_closed m (by norm_num : Nat.Prime 1627) out (dvd_mul_of_dvd_left hit _)
  have pp := (asc_mem.mp m).2.2.1
  have pd : p∣6*271 := ast_order m rm hit
  rcases pp.dvd_mul.mp pd with little|main
  · have := Nat.le_of_dvd (by decide) little
    have := ast_index m
    omega
  exact aur_no271 m ((Nat.prime_dvd_prime_iff_eq pp (by norm_num)).mp main)

theorem aur_interval {M d : ℕ} (pos : 0<M)
    (h : (200:ℚ)/363≤(1+1/(2:ℚ)^31)*2^d/(3*M)) :
    3*M<2^(d+1) ∧ 200*(3*M)*2^31≤363*2^d*(2^31+1) := by
  have le := (le_div_iff₀ (by positivity : (0:ℚ)<3*M)).mp h
  have step : 200*(3*M)*2^31≤363*2^d*(2^31+1) := by
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast
    linarith only [le]
  refine ⟨?_,step⟩
  rw [pow_succ]
  omega

theorem aur_price (m : T∈ascCandidates S p) (cost : oddCost S T=2) :
    ∃ r∈T,r∣arnU p ∧ r%8=3 ∧ ∃ z∈S,z%3=2 ∧ z∣r+1 ∧ ∃ w∈S,aubOdd S T=z*w ∧
      ∃ d : ℕ,d+charge T 2=p ∧ 2^d<3*(z*w) ∧ 3*(z*w)<2^(d+1) ∧
        200*(3*(z*w))*2^31≤363*2^d*(2^31+1) := by
  obtain ⟨_,shape,_,_,_,_,_,_,_,_,_,r,rm,rd,mod,z,zm,res,dv⟩ := asc_mem.mp m
  have zp := asc_base shape (mem_insert_of_mem (b:=2) zm)
  have pos : 0<charge T z := zp.factorization_pos_of_dvd
    (show shiftProduct T≠0 from (prod_pos (fun q (_ : q∈T) => Nat.succ_pos q)).ne')
    (dv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) rm))
  obtain ⟨w,wm,eq⟩ := aub_pair zm pos cost
  obtain ⟨lo,_⟩ := aub_exponents m
  let d := p-charge T 2
  have split : d+charge T 2=p := by unfold d;omega
  obtain ⟨_,upper,_,bound⟩ := aub_scale m d split
  have low := aub_product m
  rw [cost] at low
  norm_num1 at low
  rw [eq] at upper bound
  have wp := asc_base shape (mem_insert_of_mem (b:=2) wm)
  exact ⟨r,rm,rd,mod,z,zm,res,dv,w,wm,eq,d,split,upper,
    aur_interval (Nat.mul_pos zp.pos wp.pos) (low.trans bound)⟩

#print axioms aur_no271
#print axioms aur_no1627
#print axioms aur_interval
#print axioms aur_price

end FiveSeedForest
