import EvenFiveSeedSlices
import OddFiveFullBudget

namespace EvenFiveOrders
open OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

def oddPart (a : ℕ) := a / 2^(a.factorization 2)
private theorem decomp (a : ℕ) : 2^(a.factorization 2)*oddPart a=a :=
  Nat.ordProj_mul_ordCompl_eq_self a 2
private theorem odd_part {a : ℕ} (ha : a≠0) : Odd (oddPart a) :=
  Nat.not_even_iff_odd.mp (fun ev => Nat.not_dvd_ordCompl Nat.prime_two ha (even_iff_two_dvd.mp ev))

private theorem bin_base (r : ℕ) : (2:ℕ)^(2^r)=2 ∨ 4≤2^(2^r) := by
  cases r with
  | zero => simp
  | succ r =>
    right
    have exp : 2≤2^(r+1) := by
      have pos : 0<(2:ℕ)^r := by positivity
      rw [pow_succ]
      omega
    exact Nat.pow_le_pow_right (by decide : 0<2) exp

theorem support_budget {a b n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (cop : a.Coprime b) (div : a*b∣2*n) :
    (a.primeFactors.erase 2).card+(b.primeFactors.erase 2).card ≤ padicValNat 2 n+1 := by
  let S (x : ℕ) := x.primeFactors.erase 2
  have into {x : ℕ} (dx : x∣2*n) : S x ⊆ S n := by
    intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp mem
    rcases pp.dvd_mul.mp (pd.trans dx) with d|d
    · exact (ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)).elim
    · exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pp,d,h.2.ne'⟩⟩
  have disj : Disjoint (S a) (S b) := by
    apply Finset.disjoint_left.mpr
    intro p pa pb
    have ma := Nat.mem_primeFactors.mp (Finset.mem_erase.mp pa).2
    have mb := Nat.mem_primeFactors.mp (Finset.mem_erase.mp pb).2
    exact ma.1.not_dvd_one (cop ▸ Nat.dvd_gcd ma.2.1 mb.2.1)
  have sub : S a ∪ S b ⊆ S n := Finset.union_subset (into ((dvd_mul_right ..).trans div)) (into ((dvd_mul_left ..).trans div))
  have both := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj] at both
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have count : (S n).card+1=n.primeFactors.card := Finset.card_erase_add_one two
  have cap := UnitaryComponentHeight.support_card_bound h
  change (S a).card+(S b).card≤_
  omega

/-- Simultaneous original-base orders at arbitrary exponents. -/
theorem slice_orders {n j k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (mjk : padicValNat 2 n=j*k) (ko : Odd k) (ok : j%20≠10) :
    let e := n.factorization 5
    (∀ d, d∣oddPart e → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣5^e+1 ∧
        orderOf (5:ZMod p)=2^(e.factorization 2+1)*d) ∧
    (∀ d, d∣oddPart j → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣2^j+1 ∧
        orderOf (2:ZMod p)=2^(j.factorization 2+1)*d) ∧
    (oddPart e).divisors.card+(oddPart j).divisors.card ≤ padicValNat 2 n+1 := by
  let e := n.factorization 5
  have fiveD := (show 5∣5^2 by decide).trans (((hs 5).mpr rfl).2.2)
  have ep : 0<e := Nat.prime_five.factorization_pos_of_dvd h.2.ne' fiveD
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have jp : j≠0 := by rintro rfl; simp_all
  obtain ⟨sq,div⟩ := squarefree_pair h hs mjk ko ok
  have sq2 := sq.squarefree_of_dvd (dvd_mul_right _ _)
  have sq5 := sq.squarefree_of_dvd (dvd_mul_left _ _)
  have s2 : Squarefree ((2:ℕ)^(2^(j.factorization 2)*oddPart j)+1) := by rwa [decomp]
  have s5 : Squarefree ((5:ℕ)^(2^(e.factorization 2)*oddPart e)+1) := by rwa [decomp]
  have base5 : (5:ℕ)^(2^(e.factorization 2))=2 ∨ 4≤5^(2^(e.factorization 2)) := Or.inr
    ((by decide : 4≤5).trans (Nat.le_self_pow (by positivity : (2:ℕ)^(e.factorization 2)≠0) 5))
  have w2 := binomial_orders (odd_part jp) s2 (bin_base _)
  have w5 := binomial_orders (odd_part ep.ne') s5 base5
  rw [decomp] at w2 w5
  rw [pow_mul] at s2 s5
  have c2 := divisor_count_le_seed (seeds_for_base (odd_part jp) s2 (bin_base _))
  have c5 := divisor_count_le_seed (seeds_for_base (odd_part ep.ne') s5 base5)
  rw [←pow_mul,decomp] at c2 c5
  have budget := (Nat.add_le_add c2 c5).trans (support_budget h (Nat.coprime_of_squarefree_mul sq) div)
  exact ⟨by simpa using w5,by simpa using w2,by rw [Nat.add_comm]; exact budget⟩

/-- For m divisible by two exactly once, every eligible odd divisor d≥5 of
m/2 forces TWO square-seed witnesses even when v₅(n) is even. -/
theorem sliced_double {n t d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (m2 : padicValNat 2 n=2*t) (ht : Odd t) (hd : d∣t) (five : ¬5∣d) (big : 5≤d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣2^(padicValNat 2 n)+1 ∧ q∣2^(padicValNat 2 n)+1 ∧
      orderOf (2:ZMod p)=4*d ∧ orderOf (2:ZMod q)=4*d := by
  obtain ⟨k,eq⟩ := hd
  have od := ht.of_dvd_nat (show d∣t from ⟨k,eq⟩)
  have ko := ht.of_dvd_nat (show k∣t from ⟨d,eq.trans (Nat.mul_comm _ _)⟩)
  have jk : padicValNat 2 n=(2*d)*k := by rw [m2,eq]; ring
  have no : (2*d)%20≠10 := by omega
  have ss := (squarefree_pair h hs jk ko no).1.squarefree_of_dvd (dvd_mul_right _ _)
  have ss' : Squarefree (4^d+1) := by rwa [pow_mul] at ss
  obtain ⟨p,q,pp,qp,ne,pd,qd,po,qo⟩ := two_primitive_all_divisors od ss' dvd_rfl big
  have seed := odd_divisor_seed (b:=4) ht (show d∣t from ⟨k,eq⟩)
  have lifting {v : ℕ} (o : orderOf (4:ZMod v)=2*d) : orderOf (2:ZMod v)=4*d :=
    lift_order (2:ZMod v) 1 d (by norm_num at o ⊢; exact o)
  rw [m2,pow_mul]
  exact ⟨p,q,pp,qp,ne,pd.trans seed,qd.trans seed,lifting po,lifting qo⟩

/-- Count all indices of the quinary odd part and of a specified binary
part, with a uniform canonical choice in the exceptional residue class. -/
theorem canonical_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    let m := padicValNat 2 n
    let j := if m%20=10 then m/5^(m.factorization 5) else m
    (oddPart (n.factorization 5)).divisors.card+(oddPart j).divisors.card ≤ m+1 := by
  let m := padicValNat 2 n
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  obtain ⟨j,k,jk,ko,good,g1,g2⟩ := usable_slice m mp
  have budget := (slice_orders h hs jk ko good).2.2
  have defj : (if m%20=10 then m/5^(m.factorization 5) else m)=j := by
    split_ifs with e
    · exact (g2 e).symm
    · exact (g1 e).symm
  change (oddPart (n.factorization 5)).divisors.card+(oddPart (if m%20=10 then m/5^(m.factorization 5) else m)).divisors.card ≤ m+1
  rwa [defj]

#print axioms canonical_budget
#print axioms slice_orders
#print axioms sliced_double
end EvenFiveOrders
