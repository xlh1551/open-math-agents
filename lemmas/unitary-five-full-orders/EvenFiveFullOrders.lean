import EvenFiveExceptionalIndex
namespace EvenFiveOrders
open OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

private theorem full_pair {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    let B := 2^(padicValNat 2 n)+1
    let A := 5^(n.factorization 5)+1
    B.Coprime A ∧ B*A∣2*n := by
  let B := 2^(padicValNat 2 n)+1
  let A := 5^(n.factorization 5)+1
  have htwo := two_dvd_of_isUnitaryPerfect h
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,htwo,h.2.ne'⟩
  have fiveD := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have five := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,fiveD,h.2.ne'⟩
  have ep := Nat.prime_five.factorization_pos_of_dvd h.2.ne' fiveD
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' htwo
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have sub : ({2,5}:Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset two (Finset.singleton_subset_iff.mpr five)
  have pair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair (by decide : (2:ℕ)≠5),Nat.factorization_def n Nat.prime_two,prod_eq_two_mul h] at pair
  have div : B*A∣2*n := by simpa only [A,B,Nat.add_comm 1] using pair
  refine ⟨Nat.coprime_of_dvd ?_,div⟩
  intro p pp pb pa
  have p2 : p≠2 := by rintro rfl; have even := dvd_pow_self 2 mp.ne';  omega
  have p5 : p≠5 := by rintro rfl; have ff := dvd_pow_self 5 ep.ne';  omega
  have pSq := (Nat.mul_dvd_mul pb pa).trans div
  have cop := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
  exact p5 ((hs p).mp ⟨pp,p2,cop.dvd_of_dvd_mul_left (by simpa [pow_two] using pSq)⟩)

private theorem local_double {n t d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (hm : padicValNat 2 n=2*t)
    (ht : Odd t) (hd : d∣t) (good : ¬5∣d) :
    Squarefree (4^d+1) := by
  obtain ⟨k,eq⟩ := hd
  have ko := ht.of_dvd_nat (show k∣t from ⟨d,eq.trans (Nat.mul_comm _ _)⟩)
  have jk : padicValNat 2 n=(2*d)*k := by rw [hm,eq]; ring
  have ss := (squarefree_pair h hs jk ko (by omega)).1.squarefree_of_dvd (dvd_mul_right _ _)
  rwa [pow_mul] at ss

/-- Distinct-prime budget for the full exponents, including the binary
class in which the seed contains a repeated power of five. -/
theorem full_binary_budget {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (hm : padicValNat 2 n=2*t) (ht : Odd t) :
    PrimitiveSeeds 4 t ∧
    (oddPart (n.factorization 5)).divisors.card+t.divisors.card+
        (t.divisors.filter (fun d => 5≤d ∧ ¬5∣d)).card ≤ padicValNat 2 n+1 := by
  have seeds : PrimitiveSeeds 4 t := by
    intro d hd
    by_cases five : 5∣d
    · obtain ⟨p,pp,p2,ps,ord⟩ := exceptional_witness h hs hm ht hd five
      exact ⟨p,pp,p2,ps,by simpa using ord⟩
    · have sq := local_double h hs hm ht hd five
      have od := ht.of_dvd_nat hd
      obtain ⟨p,pp,p2,ps,ord⟩ := primitive_seeds (by decide : 4≤4) od sq d dvd_rfl
      exact ⟨p,pp,p2,ps.trans (odd_divisor_seed ht hd),ord⟩
  have binary := weighted_seed_count ht seeds (fun d => 5≤d ∧ ¬5∣d) (by
    intro d hd good
    have sq := local_double h hs hm ht hd good.2
    obtain ⟨p,q,pp,qp,ne,pd,qd,hp,hq⟩ := two_primitive_all_divisors (ht.of_dvd_nat hd) sq dvd_rfl good.1
    have step := odd_divisor_seed (b:=4) ht hd
    exact ⟨p,q,pp,qp,ne,pd.trans step,qd.trans step,hp,hq⟩)
  let e := n.factorization 5
  let r := e.factorization 2
  have ss := (squarefree_pair h hs (j:=2) (k:=t) hm ht (by decide)).1.squarefree_of_dvd (dvd_mul_left _ _)
  have eq : 2^r*oddPart e=e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have sq5 : Squarefree ((5^(2^r))^(oddPart e)+1) := by rwa [←pow_mul,eq]
  have fiveD := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have ep : e≠0 := (Nat.prime_five.factorization_pos_of_dvd h.2.ne' fiveD).ne'
  have od : Odd (oddPart e) := Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two ep (even_iff_two_dvd.mp ev))
  have base : 4≤5^(2^r) := (by decide : 4≤5).trans (Nat.le_self_pow (by positivity : (2:ℕ)^r≠0) 5)
  have quinary := divisor_count_le_seed (primitive_seeds base od sq5)
  rw [←pow_mul,eq] at quinary
  obtain ⟨cop,div⟩ := full_pair h hs
  have bound := support_budget h cop div
  rw [hm,pow_mul] at bound
  change ((4^t+1).primeFactors.erase 2).card+((5^e+1).primeFactors.erase 2).card ≤ 2*t+1 at bound
  refine ⟨seeds,?_⟩
  change (oddPart e).divisors.card+t.divisors.card+_≤_
  omega

/-- Every exponent divisor from BOTH full odd parts is counted; there is
no excluded congruence class for m or parity requirement on e. -/
theorem unrestricted_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    (oddPart (n.factorization 5)).divisors.card+(oddPart (padicValNat 2 n)).divisors.card ≤ padicValNat 2 n+1 := by
  let m := padicValNat 2 n
  by_cases ok : m%20≠10
  · exact (slice_orders h hs (j:=m) (k:=1) (by simp [m]) (by decide) ok).2.2
  · let t := m/2
    have m2 : m=2*t := by dsimp [t]; omega
    have ht : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
    have fs : t.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd ht.not_two_dvd_nat
    have tp : t≠0 := by have := Nat.odd_iff.mp ht; omega
    have r : m.factorization 2=1 := by
      rw [m2,Nat.factorization_mul (by decide : 2≠0) tp,Finsupp.add_apply,Nat.prime_two.factorization_self,fs,add_zero]
    have oddM : oddPart m=t := by rw [oddPart,r,pow_one,m2,Nat.mul_div_cancel_left _ (by decide)]
    have b := (full_binary_budget h hs m2 ht).2
    change (oddPart (n.factorization 5)).divisors.card+(oddPart m).divisors.card≤_
    rw [oddM]
    omega

#print axioms full_binary_budget
#print axioms unrestricted_budget
end EvenFiveOrders
