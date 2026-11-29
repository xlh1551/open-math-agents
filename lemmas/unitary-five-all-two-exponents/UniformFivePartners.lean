import UniformFiveRange
import FermatForestBudget

namespace UniformFive
open EvenFiveSource FermatSuccessor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def quinary (n : ℕ) := (5^(n.factorization 5)+1).primeFactors.erase 2
def rootPrimes (n : ℕ) := (binary n).erase 5 ∪ quinary n
def outsideRoots (n : ℕ) := simple n \ rootPrimes n

/-- The simple prime factors of the two starting values are disjoint at all
two-exponents. Five itself is removed when it divides the binary value. -/
theorem uniform_roots {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    rootPrimes n ⊆ simple n ∧ Disjoint ((binary n).erase 5) (quinary n) := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,s2,_,_,_,_,s7,_⟩ := facts hP (hK5 _) E
  have mpos := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mpos
  have fd := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have epos := Nat.prime_five.factorization_pos_of_dvd h.2.ne' fd
  constructor
  · intro p hm
    rcases Finset.mem_union.mp hm with b|a
    · obtain ⟨p5,b⟩ := Finset.mem_erase.mp b
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp b
      have p2 : p≠2 := by rintro rfl; have := dvd_pow_self 2 mpos.ne'; change 2∣2^(padicValNat 2 n)+1 at dv; omega
      exact s2 p pp p2 (by simpa using p5) dv
    · obtain ⟨p2,a⟩ := Finset.mem_erase.mp a
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp a
      have p5 : p≠5 := by rintro rfl;have := dvd_pow_self 5 epos.ne';omega
      exact s7 p pp p2 (by simpa using p5) (by simpa only [Nat.add_comm 1] using dv)
  · apply Finset.disjoint_left.mpr
    intro p b a
    obtain ⟨p5,b⟩ := Finset.mem_erase.mp b
    obtain ⟨p2,a⟩ := Finset.mem_erase.mp a
    obtain ⟨pp,bd,_⟩ := Nat.mem_primeFactors.mp b
    have ad := Nat.dvd_of_mem_primeFactors a
    have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
    have five := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,fd,h.2.ne'⟩
    have sub : ({2,5}:Finset ℕ)⊆n.primeFactors := Finset.insert_subset two (Finset.singleton_subset_iff.mpr five)
    have div := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
    rw [Finset.prod_pair (by decide : (2:ℕ)≠5),Nat.factorization_def n Nat.prime_two,prod_eq_two_mul h] at div
    have bd' : p∣1+2^(padicValNat 2 n) := by simpa only [Nat.add_comm 1] using bd
    have ad' : p∣1+5^(n.factorization 5) := by simpa only [Nat.add_comm 1] using ad
    have sq := (Nat.mul_dvd_mul bd' ad').trans div
    have cop := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
    exact p5 ((hs p).mp ⟨pp,p2,cop.dvd_of_dvd_mul_left (by simpa [pow_two] using sq)⟩)

theorem uniform_matching {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    let G := ((simple n \ heavy n) \ pureLeaves n)
    ∃ f : ℕ → ℕ, Set.InjOn f (↑G : Set ℕ) ∧
      ∀ s∈G, f s∈outsideRoots n ∧ f s∣s+1 ∧ f s<s := by
  classical
  let G := ((simple n \ heavy n) \ pureLeaves n)
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,_,s3,s4,_,_,_,s8⟩ := facts hP (hK5 _) E
  have parent {s : ℕ} (g : s∈G) : s∈simple n := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp g).1).1
  have pick {s : ℕ} (g : s∈G) : ∃ q∈outsideRoots n, q∣s+1 ∧ q<s := by
    have sm := parent g
    have prime := (hP s sm).1
    have not3 : s%4≠3 := fun eq => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp g).1).2 (Finset.mem_filter.mpr ⟨sm,eq⟩)
    have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (hP s sm).2)
    let u := (s+1)/2
    have ue : s+1=2*u ∧ ¬2∣u := by dsimp [u]; omega
    have nz : u≠0 := by omega
    have nonone : ordCompl[5] u≠1 := by
      intro one
      have dec := Nat.ordProj_mul_ordCompl_eq_self u 5
      change 5^(u.factorization 5)*ordCompl[5] u=u at dec
      rw [one,mul_one] at dec
      have value : (s+1).factorization 5=u.factorization 5 := by
        rw [ue.1,Nat.factorization_mul (by decide) nz,Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣2),zero_add]
      exact (Finset.mem_sdiff.mp g).2 (Finset.mem_filter.mpr ⟨sm,by rw [value,dec];exact ue.1⟩)
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd nonone
    have du := qd.trans (Nat.ordCompl_dvd u 5)
    have edge := du.trans (ue.1 ▸ dvd_mul_left u 2)
    have q2 : q≠2 := fun eq => ue.2 (eq ▸ du)
    have q5 : q≠5 := fun eq => Nat.not_dvd_ordCompl Nat.prime_five nz (eq ▸ qd)
    have skip : q∉({5}:Finset ℕ) := by simpa using q5
    have qm := s1 q qp q2 skip s sm edge
    have external : q∉rootPrimes n := by
      intro root
      rcases Finset.mem_union.mp root with b|a
      · exact s4 q qp q2 skip (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase b)) s sm edge
      · exact s8 q qp q2 skip (by simpa only [Nat.add_comm 1] using Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase a)) s sm edge
    have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) du
    have := prime.two_le
    exact ⟨q,Finset.mem_sdiff.mpr ⟨qm,external⟩,edge,by omega⟩
  let f (s : ℕ) := if hm : s∈G then (pick hm).choose else 0
  have spec (s : ℕ) (hm : s∈G) : f s∈outsideRoots n ∧ f s∣s+1 ∧ f s<s := by
    rw [show f s=(pick hm).choose from dif_pos hm]; exact (pick hm).choose_spec
  refine ⟨f,?_,spec⟩
  intro s sm u um eq
  have fm := (Finset.mem_sdiff.mp (spec u um).1).1
  have fst := (spec s sm).2.1
  rw [eq] at fst
  exact s3 _ (hP _ fm).1 (hP _ fm).2 (Finset.mem_filter.mp fm).2 s (parent sm) u (parent um) fst (spec u um).2.1

end UniformFive
