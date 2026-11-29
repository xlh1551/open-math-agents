import MultiRepeatCyclotomic
namespace MultiRepeat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
theorem source_mem {n b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (source : b∈n.primeFactors)
    (hp : p.Prime) (p2 : p≠2) (d : p∣b^(n.factorization b)+1) : p∈n.primeFactors := by
  have into := Finset.dvd_prod_of_mem (fun a : ℕ => 1+a^n.factorization a) source
  rw [prod_eq_two_mul h, Nat.add_comm 1] at into
  have pn := (hp.dvd_mul.mp (d.trans into)).resolve_left (fun hv => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hv))
  exact Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩

theorem order_at_half {b p s : ℕ} (pp : p.Prime) (p2 : p≠2) (div : p∣b^(2^s)+1) :
    orderOf (b:ZMod p) = 2^(s+1) := by
  let : Fact p.Prime := ⟨pp⟩
  have neg : (b:ZMod p)^(2^s) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have two : (2:ZMod p)≠0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)))
  apply orderOf_eq_prime_pow (p:=2)
  · rw [neg]
    intro eq
    exact two (by linear_combination -eq)
  · rw [pow_succ,pow_mul,neg]
    norm_num

theorem pred_multiple {b p D : ℕ} (hp : p.Prime) (hD : 0<D) (order : orderOf (b:ZMod p)=D) : D∣p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (b:ZMod p)≠0 := by
    intro z
    have eq := pow_orderOf_eq_one (b:ZMod p)
    rw [order,z,zero_pow hD.ne'] at eq
    exact zero_ne_one eq
  exact order ▸ ZMod.orderOf_dvd_card_sub_one nz

/-- Every divisor of the odd multiplier forces its own prime in the same
component, even when that component has repeated factors. -/
theorem profile {b s u d : ℕ} (hb : 4≤b) (hs : 0<s) (hu : Odd u) (hd : d∣u) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^(2^s*u)+1 ∧ orderOf (b:ZMod p)=2^(s+1)*d ∧
      2^(s+1)*d∣p-1 := by
  have up : 0<u := by have := Nat.odd_iff.mp hu;omega
  have dp := Nat.pos_of_dvd_of_pos hd up
  let l := 2^s*d
  have lp : 0<l := Nat.mul_pos (by positivity) dp
  have four : 4∣2*l := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    exact ⟨2^t*d,by dsimp [l];rw [pow_succ];ring⟩
  obtain ⟨p,pp,pv,ord⟩ := primitive hb (by omega : 0<2*l) four
  have div := pv.trans (half_divides hb lp)
  obtain ⟨v,hv⟩ := hd
  have oddv : Odd v := hu.of_dvd_nat (hv ▸ dvd_mul_left ..)
  have d2 := oddv.nat_add_dvd_pow_add_pow (b^l) 1
  simp only [one_pow,←pow_mul] at d2
  have all : p∣b^(2^s*u)+1 := by rw [hv,←Nat.mul_assoc]; exact div.trans d2
  have eq : 2*l=2^(s+1)*d := by dsimp [l];rw [pow_succ];ring
  rw [eq] at ord
  have pred := pred_multiple pp (by positivity : 0<2^(s+1)*d) ord
  have p2 : p≠2 := by
    intro z
    rw [z] at pred
    have := Nat.le_of_dvd (by decide : 0<2-1) pred
    have := Nat.le_of_dvd (by positivity : 0<2^(s+1)*d) (dvd_mul_right (2^(s+1)) d)
    rw [pow_succ] at *
    have := Nat.two_pow_pos s
    omega
  exact ⟨p,pp,p2,all,ord,pred⟩

theorem divisor_count {n b s u : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (source : b∈n.primeFactors)
    (hb : 4≤b) (hs : 0<s) (hu : Odd u) (e : n.factorization b=2^s*u) :
    u.divisors.card ≤ (n.primeFactors.filter (fun p => 2^(s+1)∣p-1 ∧ p∣b^(n.factorization b)+1)).card := by
  classical
  let T := n.primeFactors.filter (fun p => 2^(s+1)∣p-1 ∧ p∣b^(n.factorization b)+1)
  have pick (d : ℕ) (dm : d∈u.divisors) : ∃ p∈T, orderOf (b:ZMod p)=2^(s+1)*d := by
    obtain ⟨p,pp,p2,div,ord,con⟩ := profile hb hs hu (Nat.dvd_of_mem_divisors dm)
    rw [←e] at div
    exact ⟨p,Finset.mem_filter.mpr ⟨source_mem h source pp p2 div,(dvd_mul_right ..).trans con,div⟩,ord⟩
  let f (d : ℕ) := if h : d∈u.divisors then (pick d h).choose else 0
  have spec (d : ℕ) (dm : d∈u.divisors) : f d∈T ∧ orderOf (b:ZMod (f d))=2^(s+1)*d := by
    rw [show f d=(pick d dm).choose from dif_pos dm]
    exact (pick d dm).choose_spec
  apply Finset.card_le_card_of_injOn f (fun d dm => (spec d dm).1)
  intro x hx y hy eq
  have ord := (spec x hx).2
  rw [eq,(spec y hy).2] at ord
  exact Nat.eq_of_mul_eq_mul_left (by positivity) ord.symm

#print axioms profile
#print axioms divisor_count
end MultiRepeat
