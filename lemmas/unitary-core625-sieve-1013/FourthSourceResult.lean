import FourthSourceNeedThree
import FourthSourceNeedSeven
import FourthSourceFirstPair
import FourthSourceSecondPair
import FourthSourceThirdPair
import FourthSourceNeedSource
import FourthSourceNo29
namespace UnitaryFourthFree.Frontier
open UnitaryFourthFree

theorem options {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h : 5 ∉ P) :
    (3 ∈ P ∧ 7 ∈ P) ∧ (11 ∈ P ∨ 13 ∈ P) ∧ (11 ∈ P ∨ 19 ∈ P) ∧ (13 ∈ P ∨ 19 ∈ P) ∧
    ∃ p ∈ ([11,23,47,59] : List ℕ), p ∈ P ∧ ∀ r ∈ P, r%3=2 → r=p := by
  have each {p : ℕ} (hp : p ∈ P) (h3 : p%3=2) (hl : p ∈ ([11,23,47,59] : List ℕ)) :
      ∃ p ∈ ([11,23,47,59] : List ℕ), p ∈ P ∧ ∀ r ∈ P, r%3=2 → r=p := by
    refine ⟨p,hl,hp,?_⟩
    intro r hr hr3
    exact C.s3 3 (by decide) (by decide) (by decide) r hr p hp (by omega) (by omega)
  refine ⟨⟨Classical.byContradiction (need_three.kill C h),Classical.byContradiction (need_seven.kill C h)⟩,?_,?_,?_,?_⟩
  · by_contra! hh; exact first_pair.kill C h hh.1 hh.2
  · by_contra! hh; exact second_pair.kill C h hh.1 hh.2
  · by_contra! hh; exact third_pair.kill C h hh.1 hh.2
  · by_cases a : 11 ∈ P
    · exact each a (by decide) (by decide)
    by_cases b : 23 ∈ P
    · exact each b (by decide) (by decide)
    by_cases c : 47 ∈ P
    · exact each c (by decide) (by decide)
    by_cases d : 59 ∈ P
    · exact each d (by decide) (by decide)
    exact (need_source.kill C h a b (no_29.kill C h) c d).elim

theorem source_in_n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hm : 128 ≤ padicValNat 2 n) (h4 : padicValNat 2 n % 4 = 2) :
    (3 ∣ n ∧ 7 ∣ n) ∧ (11 ∣ n ∨ 13 ∣ n) ∧ (11 ∣ n ∨ 19 ∣ n) ∧ (13 ∣ n ∨ 19 ∣ n) ∧
    ∃ p ∈ ([11,23,47,59] : List ℕ), p ∣ n ∧
      ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → r ≠ 5 → r%3=2 → r=p := by
  obtain ⟨hp,h5,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hs
  rw [he] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5}:Finset ℕ))
  have dd : ∀ r ∈ P, r ∣ n := fun r hr => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
  obtain ⟨⟨a,b⟩,c,d,e,⟨p,pl,pm,un⟩⟩ := options (context hp h5 E hm h4) h5
  refine ⟨⟨dd _ a,dd _ b⟩,c.imp (dd _) (dd _),d.imp (dd _) (dd _),e.imp (dd _) (dd _),p,pl,dd _ pm,?_⟩
  intro r rp rd r2 r5 r3
  apply un r _ r3
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨r2,Nat.mem_primeFactors.mpr ⟨rp,rd,h.2.ne'⟩⟩,fun hh => r5 (Finset.mem_singleton.mp hh)⟩
#print axioms options
#print axioms source_in_n
end UnitaryFourthFree.Frontier
