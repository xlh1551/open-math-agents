import OddFiveDivisorCount

/-! An effective bound for unitary perfect numbers with a fixed number of prime
power components. The prefix product times twice the number of remaining
components bounds the next component plus one. -/
namespace UnitaryComponentHeight
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)

private theorem tail_loss {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z : ℕ)
    (floor : ∀ i ∈ s, z≤ f i+1) :
    z*(∏ i ∈ s,(f i+1)) ≤ z*(∏ i ∈ s,f i)+s.card*(∏ i ∈ s,(f i+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s fresh ih =>
    have za := floor a (Finset.mem_insert_self ..)
    have ih' := ih (fun i hi => floor i (Finset.mem_insert_of_mem hi))
    let L := ∏ i ∈ s,(f i+1)
    let R := ∏ i ∈ s,f i
    change z*L ≤ z*R+s.card*L at ih'
    simp only [Finset.prod_insert fresh,Finset.card_insert_of_notMem fresh]
    change z*((f a+1)*L) ≤ z*(f a*R)+(s.card+1)*((f a+1)*L)
    have h1 := Nat.mul_le_mul_left (f a) ih'
    have h2 := Nat.mul_le_mul_right L za
    nlinarith [Nat.zero_le (s.card*L)]

/-- A prefix of an exact unitary product balance controls its smallest
remaining component, solely through the prefix denominator and tail length. -/
theorem next_component_bound {ι : Type*} {s : Finset ι} (nonempty : s.Nonempty)
    (f : ι → ℕ) (pos : ∀ i ∈ s, 0<f i) {A B z : ℕ} (bp : 0<B)
    (floor : ∀ i ∈ s, z≤f i+1)
    (balance : A*(∏ i ∈ s,(f i+1)) = 2*B*(∏ i ∈ s,f i)) :
    z ≤ 2*B*s.card := by
  let L := ∏ i ∈ s,(f i+1)
  let R := ∏ i ∈ s,f i
  have rp : 0<R := Finset.prod_pos pos
  have lt : R<L := Finset.prod_lt_prod_of_nonempty pos (fun _ _ => Nat.lt_succ_self _) nonempty
  change A*L=2*B*R at balance
  have ap : 0<A := by
    by_contra! nh
    have : A=0 := by omega
    rw [this,zero_mul] at balance
    have : 0<2*B*R := by positivity
    omega
  have gap : A<2*B := by
    by_contra! bad
    have h1 := Nat.mul_le_mul_right R bad
    have h2 := Nat.mul_lt_mul_of_pos_left lt ap
    omega
  have loss := tail_loss s f z floor
  change z*L ≤ z*R+s.card*L at loss
  have h1 := Nat.mul_le_mul_left A loss
  have h2 : (z*(2*B))*R ≤ (z*A+s.card*(2*B))*R := by
    calc (z*(2*B))*R = z*(A*L) := by rw [balance]; ring
         _ ≤ A*(z*R+s.card*L) := by nlinarith only [h1]
         _ = (z*A+s.card*(2*B))*R := by
           calc _ = z*A*R+s.card*(A*L) := by ring
                _ = _ := by rw [balance]; ring
  have h3 := Nat.le_of_mul_le_mul_right h2 rp
  have h4 := Nat.mul_le_mul_left z (show A+1≤2*B from gap)
  nlinarith only [h3,h4]

theorem balanced_product_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    {A B K : ℕ} (bp : 0<B) (len : 2*s.card≤K) (pos : ∀i∈s,0<f i)
    (bal : A*(∏ i∈s,(f i+1))=2*B*(∏ i∈s,f i)) :
    K*(B*(∏ i∈s,f i)) ≤ (K*B)^(2^s.card) := by
  induction s using Finset.induction_on_min_value f generalizing A B with
  | empty => simp
  | insert a s fresh small ih =>
    let T := insert a s
    have floor : ∀ i ∈ T, f a+1≤f i+1 := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · rfl
      · exact Nat.succ_le_succ (small i h)
    have low := next_component_bound (s:=T) (Finset.insert_nonempty ..) f pos bp floor bal
    have qle : f a ≤ K*B := by
      have := Nat.mul_le_mul_right B len
      change f a+1 ≤ 2*B*(insert a s).card at low
      nlinarith only [low,this]
    have pa := pos a (Finset.mem_insert_self ..)
    have bal' : (A*(f a+1))*(∏i∈s,(f i+1)) = 2*(B*f a)*(∏i∈s,f i) := by
      simp only [Finset.prod_insert fresh] at bal
      nlinarith only [bal]
    have endb := ih (A:=A*(f a+1)) (B:=B*f a) (Nat.mul_pos bp pa)
      (by rw [Finset.card_insert_of_notMem fresh] at len; omega)
      (fun i hi => pos i (Finset.mem_insert_of_mem hi)) bal'
    have base : K*(B*f a) ≤ (K*B)^2 := by
      simpa only [pow_two,Nat.mul_assoc] using Nat.mul_le_mul_left (K*B) qle
    simp only [Finset.prod_insert fresh,Finset.card_insert_of_notMem fresh]
    calc K*(B*(f a*∏i∈s,f i)) = K*((B*f a)*∏i∈s,f i) := by ring
         _ ≤ _ := endb
         _ ≤ ((K*B)^2)^(2^s.card) := Nat.pow_le_pow_left base _
         _ = _ := by rw [←pow_mul,pow_succ (2:ℕ) s.card,Nat.mul_comm 2 (2^s.card)]

/-- At fixed prime-support size the search space is explicitly finite. -/
theorem unitary_height {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n ≤ (2*n.primeFactors.card)^(2^n.primeFactors.card) := by
  let q := fun p => p^(n.factorization p)
  have pos : ∀ p ∈ n.primeFactors,0<q p := fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have kpos : 0<2*n.primeFactors.card :=
    Nat.mul_pos (by decide) (Finset.card_pos.mpr ⟨2,two⟩)
  have bal : 1*(∏ p∈n.primeFactors,(q p+1))=2*1*(∏ p∈n.primeFactors,q p) := by
    simp only [q,one_mul,mul_one,prod_primeFactors_pow_self h.2.ne']
    simpa [Nat.add_comm] using prod_eq_two_mul h
  have b := balanced_product_bound _ q (A:=1) (B:=1) (K:=2*n.primeFactors.card)
    (by decide) le_rfl pos bal
  simp only [q,prod_primeFactors_pow_self h.2.ne',one_mul,mul_one] at b
  exact (Nat.le_mul_of_pos_left n kpos).trans b

/-- With odd 3-adic valuation, a given exponent m at two bounds n explicitly. -/
theorem unitary_height_at_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : Odd (n.factorization 3)) :
    n ≤ (2*(padicValNat 2 n+1))^(2^(padicValNat 2 n+1)) := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have c := OddFiveSeeds.odd_prime_count_le_two_exponent h h3
  have cc := Finset.card_erase_add_one two
  have le : n.primeFactors.card≤padicValNat 2 n+1 := by omega
  exact (unitary_height h).trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide) le)))

/-- Each odd prime-power component contributes at least one factor of two. -/
theorem support_card_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  let s := n.primeFactors.erase 2
  let c := fun p : ℕ => 1+p^(n.factorization p)
  have dv : ∀ p∈s, 2 ∣ c p := by
    intro p hp
    have mem := Finset.mem_erase.mp hp
    have od := (Nat.prime_of_mem_primeFactors mem.2).odd_of_ne_two mem.1
    have o := Nat.odd_iff.mp (show Odd (p^(n.factorization p)) from od.pow)
    dsimp [c]
    omega
  have div : 2^s.card ∣ ∏ p∈s,c p := by
    simpa using Finset.prod_dvd_prod_of_dvd (s:=s) (fun _ => (2:ℕ)) c dv
  have all := Finset.prod_dvd_prod_of_subset s n.primeFactors c (Finset.erase_subset ..)
  change (∏ p∈s,c p) ∣ ∏ p∈n.primeFactors,(1+p^n.factorization p) at all
  rw [prod_eq_two_mul h] at all
  have bound := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : 2≠0) h.2.ne')).mp (div.trans all)
  rw [Nat.factorization_mul (by decide : 2≠0) h.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_self,Nat.factorization_def n Nat.prime_two] at bound
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have card : s.card+1=n.primeFactors.card := Finset.card_erase_add_one two
  omega

/-- The whole set of unitary perfect numbers with bounded 2-adic valuation
is finite, with an interval bound independent of their odd components. -/
theorem finite_at_bounded_two (M : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n ≤ M}.Finite := by
  apply (Set.finite_Iic ((2*(M+2))^(2^(M+2)) : ℕ)).subset
  intro n hn
  obtain ⟨h,hm⟩ := hn
  have bc := support_card_bound h
  have le : n.primeFactors.card≤M+2 := by omega
  exact (unitary_height h).trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide) le)))

#print axioms finite_at_bounded_two
#print axioms next_component_bound
#print axioms unitary_height
#print axioms unitary_height_at_two
end UnitaryComponentHeight
