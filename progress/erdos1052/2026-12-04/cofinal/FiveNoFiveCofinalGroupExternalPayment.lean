import FiveSourceGroupBalance
import FiveNoFiveCofinalForestDenominatorLimit

namespace FiveDirectCount

open FiveNoFive FiveSeedForest Finset

set_option maxHeartbeats 2000000

/-- With every exponent in the group large, the product of their
normalized source factors is uniformly close to one. -/
private theorem normalized_group_factor_bound {n k : ℕ} {S A : Finset ℕ}
    (D : Data n S) (sub : A⊆S) (e : ∀ q∈A,k≤n.factorization q) :
    (∏ q∈A,(1+1/(q:ℚ)^n.factorization q))≤1+31/((k:ℚ)+1) := by
  let u : ℚ := 1/((k:ℚ)+1)
  have size : S.card=5 := by rcases D.shape with h|h <;> rw [h] <;> decide
  have aSize := (card_le_card sub).trans_eq size
  have u0 : 0≤u := by dsimp [u]; positivity
  have u1 : u≤1 := by
    dsimp [u]
    exact (div_le_iff₀ (by positivity : (0:ℚ)<(k:ℚ)+1)).mpr (by simp)
  have small (q : ℕ) (hq : q∈A) : 1/(q:ℚ)^n.factorization q≤u := by
    have qp := ((D.repeated q).mp (sub hq)).1
    have l : k+1≤q^n.factorization q := Nat.succ_le_of_lt <|
      (Nat.lt_two_pow_self (n:=k)).trans_le ((Nat.pow_le_pow_left qp.two_le k).trans
        (Nat.pow_le_pow_right qp.pos (e q hq)))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l)
  have higher (j : ℕ) (hj : 0<j) : u^j≤u := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ u0 u1) u0).trans_eq (one_mul u)
  calc
    _ ≤ ∏ _q∈A,(1+u) := prod_le_prod (s:=A)
      (f:=fun q : ℕ => (1:ℚ)+1/(q:ℚ)^n.factorization q) (g:=fun _ => 1+u)
      (fun _ _ => by positivity) (fun q hq => add_le_add le_rfl (small q hq))
    _ = (1+u)^A.card := by simp
    _ ≤ (1+u)^5 := pow_le_pow_right₀ (le_add_of_nonneg_right u0) aSize
    _ ≤ 1+31*u := by
      calc
        (1+u)^5 = 1+5*u+10*u^2+10*u^3+5*u^4+u^5 := by ring
        _ ≤ 1+5*u+10*u+10*u+5*u+u := by
          gcongr <;> exact higher _ (by decide)
        _ = _ := by ring
    _ = _ := by simp only [u]; ring

private theorem group_denominator_pos {n : ℕ} {S A : Finset ℕ}
    (D : Data n S) (sub : A⊆S) : 0<groupDenominator n S A :=
  prod_pos fun q hq => pow_pos (((D.repeated q).mp (sub hq)).1.pos) _

private theorem group_coefficient_bound {n : ℕ} {S A : Finset ℕ}
    (D : Data n S) (sub : A⊆S) : groupCoefficient n S A≤64*groupDenominator n S A := by
  have dp : (0:ℚ)<groupDenominator n S A := by exact_mod_cast group_denominator_pos D sub
  have normalized := normalized_group_factor_bound (k:=0) D sub (fun _ _ => Nat.zero_le _)
  have norm32 : (∏ q∈A,(1+1/(q:ℚ)^n.factorization q))≤32 := by norm_num at normalized ⊢; exact normalized
  have equality := (eq_div_iff dp.ne').mp (source_group_abundance_ratio D sub)
  have productBound :
      abundance (sourceForestUnion n S A)*(∏ q∈A,(1+1/(q:ℚ)^n.factorization q))≤(64:ℚ) := by
    calc
      _ ≤ 2*32 := mul_le_mul (sourceForestUnion_abundance_le_two D) norm32
        (prod_nonneg fun _ _ => by positivity) (by norm_num)
      _ = _ := by norm_num
  have bound := mul_le_mul_of_nonneg_right productBound dp.le
  rw [equality] at bound
  exact_mod_cast bound

/-- A nonempty collection of jointly growing repeated bases needs
arbitrarily large incoming payment from sources outside the collection. -/
theorem cofinal_growing_group_needs_external_payment
    {P : ℕ → Finset ℕ → Prop} {A : Finset ℕ}
    (data : ∀ n S, P n S → Data n S)
    (inside : ∀ n S, P n S → A⊆S) (nonempty : A.Nonempty)
    (grows : ∀ k : ℕ, ∃ n S, P n S ∧ k≤padicValNat 2 n ∧ ∀ q∈A,k≤n.factorization q) :
    ∀ k : ℕ, ∃ n S, P n S ∧ k≤padicValNat 2 n ∧
      (∀ q∈A,k≤n.factorization q) ∧
      k≤∑ q∈A,outsideGroupPayment n S A q := by
  classical
  intro K
  by_contra! no
  have samples (j : ℕ) : ∃ n S, P n S ∧ j+K≤padicValNat 2 n ∧
      (∀ q∈A,j+K≤n.factorization q) ∧ ∑ q∈A,outsideGroupPayment n S A q≤K := by
    obtain ⟨n,S,hP,hi,exps⟩ := grows (j+K)
    exact ⟨n,S,hP,hi,exps,(no n S hP (by omega) (fun q hq => (by omega : K≤j+K).trans (exps q hq))).le⟩
  choose n S spec using samples
  let Dmax := ∏ q∈A,q^K
  have denom (j : ℕ) : groupDenominator (n j) (S j) A≤Dmax := by
    apply prod_le_prod'
    intro q hq
    have pq := (((data (n j) (S j) (spec j).1).repeated q).mp (inside _ _ (spec j).1 hq)).1
    have le : outsideGroupPayment (n j) (S j) A q ≤
        ∑ v∈A,outsideGroupPayment (n j) (S j) A v :=
      single_le_sum (fun _ _ => Nat.zero_le _) hq
    exact Nat.pow_le_pow_right pq.pos (le.trans (spec j).2.2.2)
  have coeff (j : ℕ) : groupCoefficient (n j) (S j) A≤64*Dmax :=
    (group_coefficient_bound (data _ _ (spec j).1) (inside _ _ (spec j).1)).trans
      (Nat.mul_le_mul_left 64 (denom j))
  let keys := (range (Dmax+1)).product (range (64*Dmax+1))
  let key (j : ℕ) := (groupDenominator (n j) (S j) A,groupCoefficient (n j) (S j) A)
  have key_mem (j : ℕ) : key j∈keys :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (denom j)),
      mem_range.mpr (Nat.lt_succ_of_le (coeff j))⟩
  have recurring : ∃ z∈keys,∀ L : ℕ,∃ j≥L,key j=z := by
    by_contra! bad
    choose! cutoff impossible using bad
    let J := keys.sup cutoff
    exact impossible (key J) (key_mem J) J (Finset.le_sup (key_mem J)) rfl
  obtain ⟨⟨b,a⟩,_,often⟩ := recurring
  let Q (m : ℕ) (T : Finset ℕ) := ∃ j, key j=(b,a) ∧ m=n j ∧ T=S j
  have unbounded : ∀ L,∃ m T,Q m T ∧ L≤padicValNat 2 m := by
    intro L
    obtain ⟨j,hj,hkey⟩ := often L
    exact ⟨n j,S j,⟨j,hkey,rfl,rfl⟩,by have := (spec j).2.1; omega⟩
  have old (m : ℕ) (T : Finset ℕ) (hq : Q m T) : P m T := by
    obtain ⟨j,_,rfl,rfl⟩ := hq
    exact (spec j).1
  have records (m : ℕ) (T : Finset ℕ) (hq : Q m T) :
      groupDenominator m T A=b ∧ groupCoefficient m T A=a := by
    obtain ⟨j,hkey,rfl,rfl⟩ := hq
    exact Prod.mk.inj hkey
  have count (m : ℕ) (T : Finset ℕ) (hq : Q m T) : (sourceForestUnion m T A).card≤64*Dmax := by
    obtain ⟨j,_,rfl,rfl⟩ := hq
    exact Nat.lt_two_pow_self.le.trans ((two_pow_sourceForestUnion_card_le_coefficient
      (data _ _ (spec j).1) (inside _ _ (spec j).1)).trans (coeff j))
  obtain ⟨U,cofinal⟩ := exists_cofinal_membership_pattern Q (fun m T => sourceForestUnion m T A) unbounded
  have ratio (m : ℕ) (T : Finset ℕ) (hq : Q m T) :
      abundance (sourceForestUnion m T A)*(∏ q∈A,(1+1/(q:ℚ)^m.factorization q))=(a:ℚ)/b := by
    have h := source_group_abundance_ratio (data _ _ (old m T hq)) (inside _ _ (old m T hq))
    rwa [(records m T hq).1,(records m T hq).2] at h
  obtain ⟨m,T,hQ,_⟩ := unbounded 0
  have bPos : 0<b := by
    rw [←(records m T hQ).1]
    exact group_denominator_pos (data _ _ (old m T hQ)) (inside _ _ (old m T hQ))
  have target : (1:ℚ)<(a:ℚ)/b := by
    obtain ⟨v,hv⟩ := nonempty
    have vp : (0:ℚ)<v := by
      exact_mod_cast (((data _ _ (old m T hQ)).repeated v).mp (inside _ _ (old m T hQ) hv)).1.pos
    have oneFactor : 1+1/(v:ℚ)^m.factorization v≤∏ q∈A,(1+1/(q:ℚ)^m.factorization q) := by
      have le := prod_le_prod_of_subset_of_one_le
        (singleton_subset_iff.mpr hv) (f:=fun q : ℕ => (1:ℚ)+1/(q:ℚ)^m.factorization q)
        (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
      simpa only [prod_singleton] using le
    have grow : 1<∏ q∈A,(1+1/(q:ℚ)^m.factorization q) :=
      (lt_add_of_pos_right (1:ℚ) (by positivity : 0<1/(v:ℚ)^m.factorization v)).trans_le oneFactor
    rw [←ratio m T hQ]
    have one : 1≤abundance (sourceForestUnion m T A) :=
      one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)
    exact grow.trans_le (by
      nth_rw 1 [←one_mul (∏ q∈A,(1+1/(q:ℚ)^m.factorization q))]
      exact mul_le_mul_of_nonneg_right one (prod_nonneg fun _ _ => by positivity))
  refine cofinal_bounded_forest_excludes_denominator cofinal count
    (fun m T hq => sourceForestUnion_abundance_le_two (data _ _ (old m T hq))) ?_ bPos target ?_
  · intro m T hq p hp
    obtain ⟨insideN,p2,out⟩ := mem_filter.mp (sourceForestUnion_subset hp)
    have pp := Nat.prime_of_mem_primeFactors insideN
    refine ⟨pp,p2,fun dvd => ?_⟩
    rw [←(records m T hq).1,groupDenominator] at dvd
    obtain ⟨q,hqA,hit⟩ := pp.prime.exists_mem_finset_dvd dvd
    have qp := (((data _ _ (old m T hq)).repeated q).mp (inside _ _ (old m T hq) hqA)).1
    exact out (((Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow hit)).symm ▸
      inside _ _ (old m T hq) hqA)
  · intro ε εPos
    obtain ⟨L,large⟩ := exists_nat_gt (62/ε)
    let cutoff := (range L).sup (fun j => padicValNat 2 (n j))
    refine ⟨cutoff+1,?_⟩
    intro m T hq high
    obtain ⟨j,record,rfl,rfl⟩ := hq
    have jLarge : L≤j := by
      by_contra! small
      have le : padicValNat 2 (n j)≤cutoff :=
        Finset.le_sup (f:=fun j => padicValNat 2 (n j)) (mem_range.mpr small)
      omega
    have e (q : ℕ) (hq : q∈A) : L≤(n j).factorization q := by have := (spec j).2.2.1 q hq; omega
    let W := abundance (sourceForestUnion (n j) (S j) A)
    let J := ∏ q∈A,(1+1/(q:ℚ)^(n j).factorization q)
    have eq : W*J=(a:ℚ)/b := ratio _ _ ⟨j,record,rfl,rfl⟩
    have jOne : 1≤J := one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)
    have w0 : 0≤W := by dsimp [W,abundance]; positivity
    have sign : W≤(a:ℚ)/b := by
      rw [←eq]
      exact le_mul_of_one_le_right w0 jOne
    rw [abs_of_nonpos (sub_nonpos.mpr sign),neg_sub,←eq,←mul_sub_one]
    have upper : J≤1+31/((L:ℚ)+1) :=
      normalized_group_factor_bound (data _ _ (spec j).1) (inside _ _ (spec j).1) e
    calc
      _ ≤ 2*(31/((L:ℚ)+1)) := mul_le_mul
        (sourceForestUnion_abundance_le_two (data _ _ (spec j).1)) (by linarith)
        (sub_nonneg.mpr jOne) (by norm_num)
      _ = 62/((L:ℚ)+1) := by ring
      _ < ε := by
        have h := (div_lt_iff₀ εPos).mp large
        apply (div_lt_iff₀ (by positivity : (0:ℚ)<(L:ℚ)+1)).mpr
        nlinarith only [h,εPos]

#print axioms cofinal_growing_group_needs_external_payment

end FiveDirectCount
