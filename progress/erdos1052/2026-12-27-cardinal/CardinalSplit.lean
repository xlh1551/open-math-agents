import CardinalBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n A B d : ℕ} {S : Finset ℕ}

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

noncomputable def crdOutside (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  n.primeFactors \ insert 2 (sourceForest n S 2)

noncomputable def crdPower (n p : ℕ) : ℕ := p^n.factorization p

theorem crd_pos (n : ℕ) {S : Finset ℕ} {p : ℕ} (m : p ∈ crdOutside n S) :
    0 < crdPower n p :=
  pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp m).1).pos _

theorem crd_odd {p : ℕ} (m : p ∈ crdOutside n S) : Odd (crdPower n p) := by
  obtain ⟨pm, out⟩ := mem_sdiff.mp m
  have ne : p ≠ 2 := fun h => out (mem_insert.mpr (Or.inl h))
  exact ((Nat.prime_of_mem_primeFactors pm).odd_of_ne_two ne).pow

theorem crd_cover (D : Data n S) : S ⊆ crdOutside n S := by
  intro p m
  obtain ⟨pr, ne, sq⟩ := (D.repeated p).mp m
  have hit : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr, hit, D.perfect.2.ne'⟩, ?_⟩
  intro h
  have mem := (mem_insert.mp h).resolve_left ne
  have sub : sourceForest n S 2 ⊆ ordinary n S := filter_subset _ _
  exact (mem_filter.mp (sub mem)).2.2 m

theorem crd_split (D : Data n S) :
    let T := sourceForest n S 2
    let O := crdOutside n S
    let e := padicValNat 2 n
    (∏ p ∈ O, crdPower n p)*(2^e*(∏ p ∈ T, p)) = n ∧
    (∏ p ∈ O, (crdPower n p+1))*((2^e+1)*shiftProduct T) = 2*n := by
  intro T O e
  have sub : T ⊆ ordinary n S := filter_subset _ _
  have no : 2 ∉ T := fun h => (mem_filter.mp (sub h)).2.1 rfl
  have part : insert 2 T ⊆ n.primeFactors :=
    insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      two_dvd_of_isUnitaryPerfect D.perfect, D.perfect.2.ne'⟩)
      (fun _ m => (mem_filter.mp (sub m)).1)
  have two : crdPower n 2 = 2^e := by
    unfold crdPower
    rw [Nat.factorization_def n Nat.prime_two]
  have ordinaryPower (p : ℕ) (m : p ∈ T) : crdPower n p = p := by
    obtain ⟨pm, ne, out⟩ := mem_filter.mp (sub m)
    rw [crdPower, simple D (Nat.prime_of_mem_primeFactors pm) ne
      (Nat.dvd_of_mem_primeFactors pm) out, pow_one]
  have primes : (∏ p ∈ T, crdPower n p) = ∏ p ∈ T, p :=
    prod_congr rfl ordinaryPower
  have shifts : (∏ p ∈ T, (crdPower n p+1)) = shiftProduct T :=
    prod_congr rfl (fun p m => by rw [ordinaryPower p m])
  have left := prod_sdiff (f:=crdPower n) part
  have right := prod_sdiff (f:=fun p => crdPower n p+1) part
  rw [prod_insert no, two, primes] at left
  rw [prod_insert no, two, shifts] at right
  refine ⟨left.trans (Nat.prod_primeFactors_pow_factorization D.perfect.2.ne').symm,
    right.trans ?_⟩
  apply Eq.trans _ (prod_eq_two_mul D.perfect)
  exact prod_congr rfl (fun _ _ => Nat.add_comm _ _)

#print axioms crd_pos
#print axioms crd_odd
#print axioms crd_cover
#print axioms crd_split

end FiveSeedForest
