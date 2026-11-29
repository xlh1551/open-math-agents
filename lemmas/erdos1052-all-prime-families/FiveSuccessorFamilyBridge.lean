import FivePrimeOnlyRemaining
import FiveSuccessorPrimeBlock
namespace FiveSuccessorPool
open FiveNoFive FivePrimeComplementRule FivePrimeComplements FermatSquarefree Finset
set_option maxHeartbeats 14000000
set_option maxRecDepth 35000

theorem all_families_from {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n)
    (n7 : p≠7) (scan : FiveBothPool.poolTree.allUpTo 1000000000 test=true)
    (numbers : ∀u : ℕ,u%6=1 → ¬5∣u → 2^u+1∣product → u=1 ∨ u=7) :
    2≤(orderFamily n S p).card := by
  by_cases below : p≤3750
  · have res := index_one_mod_six D pp pa
    have lo := pp.two_le
    exact (local_pair_below D pp pa n7 below).trans (card_le_card (family_inclusion D pp pa (by omega)))
  by_contra! few
  have hi : 3750<p := by omega
  obtain ⟨rp,d5,n25,_⟩ := only_prime_block D big h13 pp pa (by omega) (by omega)
  let R := block p
  have om : R∈ordinary n S := (prime_block_shift D pp pa rp).1
  have form := prime_block_formula pp (by omega)
  change 3*R=2^p+1 at form
  have gt : billionThreshold<R := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 32≤p by omega)
    norm_num1 at h
    change 1000000000<R
    omega
  have rm : R∈(block p).primeFactors := Nat.mem_primeFactors.mpr ⟨rp,dvd_rfl,rp.ne_zero⟩
  obtain ⟨root,ord⟩ := block_family D pp pa (by omega) rm gt
  have famR : R∈orderFamily n S p := mem_orderFamily.mpr ⟨R,root,ord,Or.inl rfl⟩
  have small (r : ℕ) (rr : r∈ordinary n S) (dv : r∣R+1) : r≤billionThreshold := by
    by_contra! largeR
    obtain ⟨rn,R2,rs⟩ := mem_filter.mp om
    have eR : n.factorization R=1 := simple D (show R.Prime from rp) R2 (Nat.dvd_of_mem_primeFactors rn) rs
    have src : r∈aboveBillion n S R := mem_filter.mpr ⟨mem_filter.mpr ⟨rr,largeR⟩,by
      simpa only [eR,pow_one,add_comm] using dv⟩
    have fam : r∈orderFamily n S p := mem_orderFamily.mpr ⟨R,root,ord,Or.inr src⟩
    have same := card_le_one.mp (by omega : (orderFamily n S p).card≤1) r fam R famR
    subst r
    exact rp.not_dvd_one ((Nat.dvd_add_right (dvd_refl R)).mp dv)
  obtain ⟨u,hu⟩ := d5
  have primeRes := index_one_mod_six D pp pa
  have res : u%6=1 := by omega
  have five : ¬5∣u := by omega
  have power : 2^p=4*2^(p-2) := by
    conv_lhs => rw [show p=2+(p-2) by omega,pow_add]
    rfl
  have eq : 3*(R+1)=4*(2^(p-2)+1) := by omega
  have du : 2^u+1∣2^(p-2)+1 := by
    have h := (by decide : Odd 5).nat_add_dvd_pow_add_pow (2^u) 1
    simpa only [one_pow,←pow_mul,Nat.mul_comm u 5,hu] using h
  have dv := product_of_childless D big h13 om res five (eq ▸ du.trans (dvd_mul_left _ 4)) small scan
  rcases numbers u res five dv with h|h <;> omega
end FiveSuccessorPool
#print axioms FiveSuccessorPool.all_families_from
