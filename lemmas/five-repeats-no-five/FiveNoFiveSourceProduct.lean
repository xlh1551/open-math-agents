import FiveNoFiveWideBinary

namespace FiveNoFive
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

/-- The factors of the unitary divisor sum contributed by the binary
prime and the repeated primes. -/
def specialProduct (n : ℕ) (S : Finset ℕ) : ℕ :=
  ∏ p ∈ insert 2 S, (1 + p ^ n.factorization p)

/-- The odd part of the special factors supplies the roots of the
ordinary-prime forest. -/
def sourceProduct (n : ℕ) (S : Finset ℕ) : ℕ := ordCompl[2] (specialProduct n S)

private theorem special_pos (n : ℕ) (S : Finset ℕ) : 0 < specialProduct n S :=
  Finset.prod_pos fun _ _ => by positivity

theorem source_product_dvd {n : ℕ} {S : Finset ℕ} (D : Data n S) : sourceProduct n S ∣ n := by
  have sub : insert 2 S ⊆ n.primeFactors := by
    intro p pm
    rcases mem_insert.mp pm with rfl|m
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩
    · exact mem_of_repeated D m
  have all : specialProduct n S ∣ 2*n := by
    rw [←prod_eq_two_mul D.perfect]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  exact (Nat.coprime_ordCompl Nat.prime_two (special_pos n S).ne').symm.dvd_of_dvd_mul_left
    ((Nat.ordCompl_dvd (specialProduct n S) 2).trans all)

private theorem repeat_or_eleven {n z : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n)
    (mode : S = {11,17,19,41,79} ∨ n.factorization 11 = 2) (zm : z ∈ S) :
    512 ∣ n.factorization z ∨ (z = 11 ∧ n.factorization 11 = 2) := by
  have cases : z=11 ∨ z=17 ∨ z=19 ∨ z=41 ∨ z=53 ∨ z=79 := by
    rcases D.shape with h|h <;> rw [h] at zm <;> simp only [mem_insert,mem_singleton] at zm <;> tauto
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases mode with h|e
    · exact Or.inl (dvd_trans (by decide : 512 ∣ 2048) (exp11_2048_of_41 D h big h13))
    · exact Or.inr ⟨rfl,e⟩
  · exact Or.inl (exp17_512 D h13 zm)
  · exact Or.inl (dvd_trans (by decide : 512 ∣ 8192) (raisedExp19 D zm))
  · exact Or.inl (dvd_trans (by decide : 512 ∣ 8192) (raisedExp41 D zm))
  · exact Or.inl (dvd_trans (by decide : 512 ∣ 8192) (raisedExp53 D zm))
  · exact Or.inl (dvd_trans (by decide : 512 ∣ 4096) (raisedExp79 D zm))

theorem repeated_source_gap {n z q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n)
    (mode : S = {11,17,19,41,79} ∨ n.factorization 11 = 2) (zm : z ∈ S)
    (qp : q.Prime) (q2 : q ≠ 2) (hit : q ∣ 1 + z ^ n.factorization z) :
    12289 ≤ q ∨ (q = 61 ∧ n.factorization 11 = 2) := by
  rcases repeat_or_eleven D big h13 mode zm with high|⟨rfl,e⟩
  · exact Or.inl (repeated_shift_gap qp q2 high hit)
  · rw [e] at hit
    change q ∣ 2*61 at hit
    rcases qp.dvd_mul.mp hit with d|d
    · exact (q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)).elim
    · exact Or.inr ⟨(Nat.prime_dvd_prime_iff_eq qp (by norm_num1)).mp d,e⟩

theorem source_product_prime {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n)
    (mode : S = {11,17,19,41,79} ∨ n.factorization 11 = 2)
    (qp : q.Prime) (hit : q ∣ sourceProduct n S) : q ∈ ordinary n S := by
  have q2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (special_pos n S).ne' hit
  have full := hit.trans (Nat.ordCompl_dvd (specialProduct n S) 2)
  obtain ⟨p,pm,dv⟩ := qp.prime.exists_mem_finset_dvd full
  refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,hit.trans (source_product_dvd D),D.perfect.2.ne'⟩,q2,?_⟩
  intro qs
  rcases mem_insert.mp pm with rfl|ps
  · exact repeated_avoids_seed D qs (by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using dv)
  · rcases repeated_source_gap D big h13 mode ps qp q2 dv with hi|⟨rfl,_⟩
    · rcases D.shape with h|h <;> rw [h] at qs <;> simp only [mem_insert,mem_singleton] at qs <;> omega
    · exact outside_actual D (by decide : outside 61) qs

/-- All odd output of the six special factors is squarefree jointly. -/
theorem source_product_squarefree {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n)
    (mode : S = {11,17,19,41,79} ∨ n.factorization 11 = 2) : Squarefree (sourceProduct n S) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q qp sq
  have pm := mem_filter.mp (source_product_prime D big h13 mode qp ((dvd_mul_right q q).trans sq))
  exact pm.2.2 ((D.repeated q).mpr ⟨qp,pm.2.1,by simpa only [pow_two] using sq.trans (source_product_dvd D)⟩)

theorem small_source_product_prime {n q : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n)
    (mode : S = {11,17,19,41,79} ∨ n.factorization 11 = 2)
    (qp : q.Prime) (small : q < 12289) (hit : q ∣ sourceProduct n S) :
    q=3 ∨ q=43 ∨ (q=61 ∧ n.factorization 11=2) ∨ (q=11923 ∧ S={11,17,19,41,79}) := by
  have q2 := (mem_filter.mp (source_product_prime D big h13 mode qp hit)).2.1
  obtain ⟨p,pm,dv⟩ := qp.prime.exists_mem_finset_dvd (hit.trans (Nat.ordCompl_dvd (specialProduct n S) 2))
  rcases mem_insert.mp pm with rfl|ps
  · have bin : q∣2^(padicValNat 2 n)+1 := by simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using dv
    rcases mode with shape|e
    · rcases wide_binary_source D qp q2 (by omega) bin with h|h|h <;> tauto
    · rcases wide_binary_source_of_two D qp q2 big h13 e (by omega) bin with h|h <;> tauto
  · rcases repeated_source_gap D big h13 mode ps qp q2 dv with h|h
    · omega
    · exact Or.inr (Or.inr (Or.inl h))

end FiveNoFive
#print axioms FiveNoFive.source_product_squarefree
#print axioms FiveNoFive.small_source_product_prime
