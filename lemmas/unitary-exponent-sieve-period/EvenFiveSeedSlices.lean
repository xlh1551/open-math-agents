import EvenFiveGenericOrders
import UnitaryComponentHeight

namespace EvenFiveOrders
open OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

private theorem squarefree_transfer {x n : ℕ} (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (div : x∣2*n) (four : ¬4∣x) (twentyfive : ¬25∣x) : Squarefree x := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pp sq
  by_cases p2 : p=2
  · subst p; exact four sq
  have cop := (Nat.coprime_primes pp Nat.prime_two).mpr p2
  have carry : p*p∣n := (cop.mul_left cop).dvd_of_dvd_mul_left (sq.trans div)
  have eq := (hs p).mp ⟨pp,p2,by simpa only [pow_two] using carry⟩
  subst p
  exact twentyfive sq

private theorem no_25 {j : ℕ} (ok : j%20≠10) : ¬25∣2^j+1 := by
  intro dv
  have M : 2^j%25=2^(j%20)%25 := by
    conv_lhs => rw [←Nat.mod_add_div j 20,pow_add,pow_mul]
    simp [Nat.mul_mod,Nat.pow_mod]
  have test : ∀ x : Fin 20, (2^x.val+1)%25=0 → x.val=10 := by decide +kernel
  apply ok
  apply test ⟨j%20,Nat.mod_lt _ (by decide)⟩
  have hd := Nat.mod_eq_zero_of_dvd dv
  rwa [Nat.add_mod,M,← Nat.add_mod] at hd

/-- Any binary component cut to an odd quotient, avoiding the residue 10
modulo 20, gives two disjoint squarefree seeds, for arbitrary v₅(n). -/
theorem squarefree_pair {n j k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (mjk : padicValNat 2 n=j*k) (ko : Odd k) (ok : j%20≠10) :
    Squarefree ((2^j+1)*(5^(n.factorization 5)+1)) ∧
    (2^j+1)*(5^(n.factorization 5)+1) ∣ 2*n := by
  let e := n.factorization 5
  have nz := h.2.ne'
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,nz⟩
  have fiveD := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have five := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,fiveD,nz⟩
  have ep : 0<e := Nat.prime_five.factorization_pos_of_dvd nz fiveD
  have mp := Nat.prime_two.factorization_pos_of_dvd nz (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have jp : j≠0 := by rintro rfl; simp_all
  have slice := ko.nat_add_dvd_pow_add_pow (2^j) 1
  rw [one_pow,←pow_mul,←mjk] at slice
  have sub : ({2,5}:Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset two (Finset.singleton_subset_iff.mpr five)
  have pair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair (by decide : (2:ℕ)≠5),Nat.factorization_def n Nat.prime_two,prod_eq_two_mul h] at pair
  have div : (2^j+1)*(5^e+1)∣2*n := (Nat.mul_dvd_mul slice (dvd_refl (5^e+1))).trans
    (by simpa only [Nat.add_comm 1] using pair)
  have oddB : ¬2∣2^j+1 := by have := dvd_pow_self 2 jp; omega
  have fourQ : ¬4∣5^e+1 := by
    have M := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
    simp only [one_pow,Nat.ModEq] at M
    omega
  have fiveQ : ¬5∣5^e+1 := by have := dvd_pow_self 5 ep.ne'; omega
  have clear4 : Nat.Coprime 4 (2^j+1) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr oddB).pow_left 2
  have clear25 : Nat.Coprime 25 (5^e+1) :=
    (Nat.prime_five.coprime_iff_not_dvd.mpr fiveQ).pow_left 2
  exact ⟨squarefree_transfer hs div (fun dv => fourQ (clear4.dvd_of_dvd_mul_left dv))
      (fun dv => no_25 ok (clear25.dvd_of_dvd_mul_right dv)), div⟩

/-- Take the whole binary exponent except in the exceptional residue class,
where removing its full five-part produces an admissible divisor. -/
theorem usable_slice (m : ℕ) (mp : 0<m) :
    ∃ j k : ℕ, m=j*k ∧ Odd k ∧ j%20≠10 ∧
        (m%20≠10 → j=m) ∧ (m%20=10 → j=m/5^(m.factorization 5)) := by
  by_cases ok : m%20≠10
  · exact ⟨m,1,by simp,by decide,ok,fun _ => rfl,fun h => (ok h).elim⟩
  · have dv := Nat.not_dvd_ordCompl Nat.prime_five mp.ne'
    refine ⟨_,_,(Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self m 5) |>.symm,
      (show Odd 5 by decide).pow,?_,fun h => (ok h).elim,fun _ => rfl⟩
    intro eq
    apply dv
    omega

#print axioms squarefree_pair
#print axioms usable_slice
end EvenFiveOrders
