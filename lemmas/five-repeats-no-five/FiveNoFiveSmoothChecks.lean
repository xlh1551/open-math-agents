import FiveNoFiveAbundancy
namespace FiveNoFive
open Finset

theorem known_smooth {l : List ℕ} (B : Finset ℕ) {t m : ℕ}
    (pass : l.all (fun k => decide (0<k) && decide (2*k≤t+1) && (m%k==0))=true)
    (support : m≠0 ∧ m.primeFactors⊆B) :
    ∀k∈l.toFinset,k≠0 ∧ 2*k≤t+1 ∧ k.primeFactors⊆B := by
  intro k km
  have one := List.all_eq_true.mp pass k (List.mem_toFinset.mp km)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at one
  exact ⟨one.1.1.ne',one.1.2,(Nat.primeFactors_mono (Nat.dvd_of_mod_eq_zero one.2) support.1).trans support.2⟩

theorem product_basis (B : Finset ℕ) (base : ∀p∈B,p.Prime) (k : ℕ) :
    let m := (∏b∈B,b)^k
    m≠0 ∧ m.primeFactors⊆B := by
  refine ⟨pow_ne_zero _ (prod_ne_zero_iff.mpr (fun p pm => (base p pm).ne_zero)),?_⟩
  intro p pm
  have pp := Nat.prime_of_mem_primeFactors pm
  have dv := pp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors pm)
  obtain ⟨q,qm,pq⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dv
  exact ((Nat.prime_dvd_prime_iff_eq pp (base q qm)).mp pq) ▸ qm

end FiveNoFive
