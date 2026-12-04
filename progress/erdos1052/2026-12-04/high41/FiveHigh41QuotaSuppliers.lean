import FiveHigh41ForcesFiveOfSix
import FiveHigh41SupplierRoots

namespace FiveNoFive

open Finset FiveHigh41ForcesFiveOfSix

/-- For each quota prime present, its source is uniquely ordinary. -/
theorem high41_quota_suppliers {n : ℕ} {S : Finset ℕ}
    (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    ∃ Q : Finset ℕ, 5≤Q.card ∧ Q⊆quotaPrimes ∧
      ∀ q∈Q, ∃! p : ℕ, p∈ordinary n S ∧ q∣p+1 := by
  have data : ∀ q∈quotaPrimes,
      q.Prime ∧ q≠2 ∧ q∉({11,17,19,41,79}:Finset ℕ) ∧
        q≤100000 ∧ q≠3 ∧ q≠43 ∧ q≠11923 := by decide +kernel
  refine ⟨quotaPrimes.filter (fun q => q∣n),
    FiveHigh41ForcesFiveOfSix.forced D shape big h13, filter_subset _ _, ?_⟩
  intro q hq
  obtain ⟨inQ,dvdN⟩ := mem_filter.mp hq
  obtain ⟨prime,notTwo,out,cut,notThree,not43,not11923⟩ := data q inQ
  exact high41_small_ordinary_supplier D shape big h13
    prime notTwo (fun h => out (shape ▸ h)) dvdN cut notThree not43 not11923

/-- The checked 375-prime cover gives a lower bound for each supplier. -/
theorem high41_quota_supplier_lower_bounds {n p : ℕ} {S : Finset ℕ}
    (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pm : p∈ordinary n S) :
    (1087∣p+1 → 93481≤p) ∧ (1153∣p+1 → 147583≤p) ∧
    (1213∣p+1 → 46093≤p) ∧ (1291∣p+1 → 49057≤p) ∧
    (1303∣p+1 → 57331≤p) ∧ (2311∣p+1 → 4621≤p) := by
  by_cases smallP : p≤524287
  · have bounds : allowed.all (fun r => decide
        ((1087∣r+1 → 93481≤r) ∧ (1153∣r+1 → 147583≤r) ∧
         (1213∣r+1 → 46093≤r) ∧ (1291∣r+1 → 49057≤r) ∧
         (1303∣r+1 → 57331≤r) ∧ (2311∣r+1 → 4621≤r)))=true := by decide +kernel
    have inside := certifiedCover D shape big h13 (mem_filter.mpr ⟨pm,smallP⟩)
    exact of_decide_eq_true (List.all_eq_true.mp bounds p (List.mem_toFinset.mp inside))
  · exact ⟨fun _ => by omega,fun _ => by omega,fun _ => by omega,
      fun _ => by omega,fun _ => by omega,fun _ => by omega⟩

/-- A supplier below this threshold can serve at most one quota prime. -/
theorem high41_quota_shared_supplier {n p q r : ℕ} {S : Finset ℕ}
    (pm : p∈ordinary n S) (qm : q∈quotaPrimes) (rm : r∈quotaPrimes)
    (ne : q≠r) (qd : q∣p+1) (rd : r∣p+1) : 2506621≤p := by
  have pair : ∀ q∈quotaPrimes, ∀ r∈quotaPrimes, q≠r →
      q.Coprime r ∧ (q*r).Coprime 2 ∧ 2506622≤q*r*2 := by decide +kernel
  obtain ⟨coprime,oddProduct,lower⟩ := pair q qm r rm ne
  have even := even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors
    (mem_filter.mp pm).1).odd_of_ne_two (mem_filter.mp pm).2.1).add_one
  have upper := Nat.le_of_dvd (Nat.succ_pos p)
    (oddProduct.mul_dvd_of_dvd_of_dvd (coprime.mul_dvd_of_dvd_of_dvd qd rd) even)
  omega

#print axioms high41_quota_suppliers
#print axioms high41_quota_supplier_lower_bounds
#print axioms high41_quota_shared_supplier

end FiveNoFive
