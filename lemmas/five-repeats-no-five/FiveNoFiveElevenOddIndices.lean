import FiveNoFiveSixSources
namespace FiveNoFive
open Finset

def excludedElevenIndices : List ℕ := [2,3,5,7,23,29,523,1783]

private theorem odd_half_lift {n u r q : ℕ} (od : Odd u) (eq : n.factorization 11=2*u)
    (ru : r∣u) (qd : q∣11^(2*r)+1) : q∣1+11^n.factorization 11 := by
  simpa only [eq,pow_mul,Nat.add_comm 1] using
    qd.trans (by simpa only [pow_mul] using (OddFiveSeeds.odd_divisor_seed (b:=11^2) od ru))

theorem eleven_odd_indices {n u : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (od : Odd u) (eq : n.factorization 11=2*u) :
    Nat.Coprime u excludedElevenIndices.prod := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro r mem
  have primes : excludedElevenIndices.all trialPrime=true := by decide +kernel
  have pr := trialPrime_sound (List.all_eq_true.mp primes r mem)
  apply (pr.coprime_iff_not_dvd.mpr ?_).symm
  intro ru
  have hm : 11∈S := by rcases D.shape with h|h <;> rw [h] <;> decide
  have root := mem_of_repeated D hm
  have divide {q : ℕ} (qp : q.Prime) (q2 : q≠2) (qd : q∣11^(2*r)+1) : q∣n :=
    to_n qp q2 ((odd_half_lift od eq ru qd).trans (shift D root))
  have child {q z : ℕ} (qp : q.Prime) (q2 : q≠2) (qs : outside q) (qd : q∣11^(2*r)+1)
      (zp : z.Prime) (z2 : z≠2) (zq : z∣q+1) : z∣n :=
    ordinary_successor D qp q2 (outside_actual D qs) (divide qp q2 qd) zp z2 zq
  have forced := (ten_forced D big h13).2.2.2.2.2.2.1
  simp only [excludedElevenIndices,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact od.not_two_dvd_nat ru
  · exact (by decide : (11:ℕ)≠103) (unique_parent_of_13 D forced root
      (odd_half_lift od eq ru (by decide : 13∣11^(2*3)+1)))
  · exact bad_residue D (by norm_num1 : Nat.Prime 29) (by decide) (by decide) (outside_actual D (by decide))
      (child (q:=212601841) (by norm_num1) (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide))
  · exact bad_residue D (by norm_num1 : Nat.Prime 29) (by decide) (by decide) (outside_actual D (by decide))
      (divide (by norm_num1) (by decide) (by decide))
  · exact bad_residue D (by norm_num1 : Nat.Prime 281) (by decide) (by decide) (outside_actual D (by decide))
      (child (q:=201757) (by norm_num1) (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide))
  · exact D.noFive (child (q:=349) (by norm_num1) (by decide) (by decide) (by decide)
      (by decide : Nat.Prime 5) (by decide) (by decide))
  · exact bad_residue D (by norm_num1 : Nat.Prime 8369) (by decide) (by decide) (outside_actual D (by decide))
      (divide (by norm_num1) (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel)))
  · have qp : Nat.Prime 21397 := by norm_num1
    have qn := divide qp (by decide) (power_div (fuel:=12) (by decide) (by decide) (by decide +kernel))
    have idx := Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩
    have dv : 13∣1+21397^n.factorization 21397 := by
      rw [simple D qp (by decide) qn (outside_actual D (by decide)),pow_one]
      decide
    exact (by decide : (21397:ℕ)≠103) (unique_parent_of_13 D forced idx dv)

end FiveNoFive
#print axioms FiveNoFive.eleven_odd_indices
