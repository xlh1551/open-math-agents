import EvenFiveGaussianFive

namespace EvenFiveOrders.Sharp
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

/-- Every positive divisor of t outside {1,3,5} supplies two distinct primes
of exact base-four order 2d, regardless of the exponent of five in n. -/
theorem two_orders {n t d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (hm : padicValNat 2 n=2*t) (ht : Odd t) (hd : d∣t) (big : 7≤d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣4^t+1 ∧ q∣4^t+1 ∧
      orderOf (4:ZMod p)=2*d ∧ orderOf (4:ZMod q)=2*d := by
  by_cases five : 5∣d
  · exact Gaussian.double_at_five_multiples h hs hm ht hd five (by omega)
  have sq := local_double h hs hm ht hd five
  obtain ⟨p,q,pp,qp,ne,pd,qd,hp,hq⟩ :=
    two_primitive_all_divisors (ht.of_dvd_nat hd) sq dvd_rfl (by omega)
  have step := odd_divisor_seed (b:=4) ht hd
  exact ⟨p,q,pp,qp,ne,pd.trans step,qd.trans step,hp,hq⟩

private theorem small_count {t : ℕ} (ht : Odd t) :
    (t.divisors.filter (fun d => ¬7≤d)).card =
      1+(if 3∣t then 1 else 0)+(if 5∣t then 1 else 0) := by
  have nz : t≠0 := by have := Nat.odd_iff.mp ht; omega
  have eq : (t.divisors.filter (fun d => ¬7≤d)) = ({1,3,5}:Finset ℕ).filter (·∣t) := by
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors,nz,ne_eq,not_false_eq_true,and_true,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hd,sm⟩
      have := Nat.odd_iff.mp (ht.of_dvd_nat hd)
      exact ⟨by omega,hd⟩
    · rintro ⟨(rfl|rfl|rfl),hd⟩ <;> exact ⟨hd,by decide⟩
  rw [eq]
  by_cases h3 : 3∣t <;> by_cases h5 : 5∣t <;>
    simp [Finset.filter_insert,Finset.filter_singleton,h3,h5]

/-- The full two-prime divisor count, with the three exceptional indices. -/
theorem all_divisor_budget {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (hm : padicValNat 2 n=2*t) (ht : Odd t) :
    (oddPart (n.factorization 5)).divisors.card+2*t.divisors.card ≤
        padicValNat 2 n+2+(if 3∣t then 1 else 0)+(if 5∣t then 1 else 0) := by
  have seeds := (full_binary_budget h hs hm ht).1
  have binary := weighted_seed_count ht seeds (fun d => 7≤d) (fun _ hd => two_orders h hs hm ht hd)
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
  have part := Finset.card_filter_add_card_filter_not (s:=t.divisors) (fun d : ℕ => 7≤d)
  rw [small_count ht] at part
  change (oddPart e).divisors.card+2*t.divisors.card ≤ _
  omega

#print axioms two_orders
#print axioms all_divisor_budget
end EvenFiveOrders.Sharp
