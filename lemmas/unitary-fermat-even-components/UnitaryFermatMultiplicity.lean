import UnitaryFermatCore
/-! Fermat factor and even-exponent alternatives for unrestricted unitary perfect numbers.
Uses @adammcarter’s product formula and residue-two prime factor lemma. -/
namespace UnitaryFermatMultiplicity
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul exists_prime_mod3 two_dvd_of_isUnitaryPerfect)
private def component (n p : ℕ) : ℕ := 1+p^(n.factorization p)

private theorem component_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    component n p ∣ 2*n := prod_eq_two_mul h ▸ Finset.dvd_prod_of_mem (component n) hp

private theorem source {n p : ℕ} (hc : p%3=2) (he : Odd (n.factorization p)) : 3 ∣ component n p := by
  have hd := he.nat_add_dvd_pow_add_pow p 1
  rw [one_pow] at hd
  exact (show 3 ∣ p+1 by omega).trans (by simpa [component,Nat.add_comm] using hd)

private theorem collision {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (ne : p ≠ q) (a : 3 ∣ component n p) (b : 3 ∣ component n q) : 9 ∣ n := by
  have sub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  have prod := Finset.prod_dvd_prod_of_subset _ _ (component n) sub
  have bal : ∏ r ∈ n.primeFactors, component n r = 2*n := prod_eq_two_mul h
  rw [Finset.prod_pair ne,bal] at prod
  exact (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul a b).trans prod)

private theorem odd_mem {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hm : q ∈ n.primeFactors)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ component n q) : p ∈ n.primeFactors := by
  rcases hp.dvd_mul.mp (hd.trans (component_dvd h hm)) with a|a
  · exact (h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp a)).elim
  · exact Nat.mem_primeFactors.mpr ⟨hp,a,h.2.ne'⟩

private theorem succ_dvd {n p : ℕ} (he : Odd (n.factorization p)) : p+1 ∣ component n p := by
  simpa [component,Nat.add_comm] using he.nat_add_dvd_pow_add_pow p 1

private theorem square_prime {p k : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ 2^(2*k)+1) : p%4=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : ¬p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  let u := ZMod.unitOfCoprime 2 (hp.coprime_iff_not_dvd.mpr hp2).symm
  have hu : (2 : ZMod p)^(p-1) = 1 := by
    have hh := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) (pow_card_eq_one (x:=u))
    simpa [ZMod.card_units_eq_totient,Nat.totient_prime hp,u] using hh
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hh
  have hneg : (2 : ZMod p)^(2*k) = -1 := by linear_combination hh
  rcases hp.eq_two_or_odd with h|ho
  · exact (h2 h).elim
  by_contra hn
  have po : Odd ((p-1)/2) := Nat.odd_iff.mpr (by omega)
  have he : (2*k)*((p-1)/2) = (p-1)*k := by
    have ht : p-1 = 2*((p-1)/2) := by omega
    calc (2*k)*((p-1)/2) = (2*((p-1)/2))*k := by ring
         _ = (p-1)*k := congrArg (·*k) ht.symm
  have hpw := congrArg (·^((p-1)/2)) hneg
  rw [← pow_mul,he,pow_mul,hu,one_pow,po.neg_one_pow] at hpw
  have hzero : ((2:ℕ) : ZMod p) = 0 := by push_cast; linear_combination hpw
  exact hp2 ((ZMod.natCast_eq_zero_iff _ _).mp hzero)

/-- An odd-exponent prime equal to two modulo three forces a Fermat divisor.
If that divisor is different, its exponent in n must be positive and even. -/
theorem fermat_alternative {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (z2 : z ≠ 2) (zc : z%3=2) (ze : Odd (n.factorization z)) (h9 : ¬9∣n) :
    Even (padicValNat 2 n) ∧ ∃ p : ℕ, p.Prime ∧ p%12=5 ∧
      p ∣ 2^(2^((padicValNat 2 n).factorization 2))+1 ∧ 0<n.factorization p ∧
      (p=z ∨ Even (n.factorization p)) := by
  let m := n.factorization 2
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have mpos : 0<m := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  have z3 := source zc ze
  have ev : Even m := by
    by_contra mOdd
    exact h9 (collision h hz two z2 z3 (source (by decide) (Nat.not_even_iff_odd.mp mOdd)))
  have mr := Nat.prime_two.factorization_pos_of_dvd mpos.ne' (even_iff_two_dvd.mp ev)
  obtain ⟨k,hk⟩ := dvd_pow_self 2 mr.ne'
  let F := 2^(2^(m.factorization 2))+1
  have f3 : F%3=2 := by
    dsimp [F]; rw [hk,pow_mul]
    simpa [one_pow,Nat.ModEq] using ((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k).add (Nat.ModEq.refl 1)
  have fd : F ∣ component n 2 := by
    have odd : Odd (m / 2^(m.factorization 2)) :=
      Nat.not_even_iff_odd.mp (fun a => Nat.not_dvd_ordCompl Nat.prime_two mpos.ne' (even_iff_two_dvd.mp a))
    have hd := odd.nat_add_dvd_pow_add_pow (2^(2^(m.factorization 2))) 1
    rw [one_pow,← pow_mul,Nat.ordProj_mul_ordCompl_eq_self] at hd
    simpa [F,m,component,Nat.add_comm] using hd
  obtain ⟨p,pp,pd,p3⟩ := exists_prime_mod3 F f3
  have p2 : p ≠ 2 := by
    rintro rfl
    have hh := pd.trans fd
    change 2 ∣ 1+2^m at hh
    have := dvd_pow_self 2 mpos.ne'
    omega
  have p4 := square_prime pp p2 (show p ∣ 2^(2*k)+1 by simpa only [F,hk] using pd)
  have pm := odd_mem h two pp p2 (pd.trans fd)
  have last : p=z ∨ Even (n.factorization p) := by
    by_contra! neither
    exact h9 (collision h pm hz neither.1 (source p3 (Nat.not_even_iff_odd.mp neither.2)) z3)
  have pos := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  simpa only [m,F,Nat.factorization_def n Nat.prime_two] using
    (show Even m ∧ ∃ p : ℕ, p.Prime ∧ p%12=5 ∧ p ∣ F ∧ 0<n.factorization p ∧
      (p=z ∨ Even (n.factorization p)) from ⟨ev,p,pp,by omega,pd,pos,last⟩)

/-- For z below 2100, an offending odd component requires a concrete second
even-exponent prime. The exceptions 11, 43 and 107 arise only in two explicit chains. -/
theorem second_even_prime {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (z2 : z ≠ 2) (z5 : z ≠ 5) (zc : z%3=2) (ze : Odd (n.factorization z)) (small : z<2100) :
    9∣n ∨ ∃ p : ℕ, p.Prime ∧ p ≠ z ∧ 0<n.factorization p ∧ Even (n.factorization p) ∧
      ((p%12=5 ∧ p ∣ 2^(2^((padicValNat 2 n).factorization 2))+1) ∨
        (z=257 ∧ (p=11 ∨ p=43)) ∨ (z=641 ∧ p=107)) := by
  by_cases h9 : 9∣n
  · exact Or.inl h9
  right
  obtain ⟨_,p,pp,pc,pd,pos,po⟩ := fermat_alternative h hz z2 zc ze h9
  by_cases ne : p≠z
  · exact ⟨p,pp,ne,pos,po.resolve_left ne,Or.inl ⟨pc,pd⟩⟩
  obtain rfl := not_not.mp ne
  have hdiv := succ_dvd ze
  rcases UnitaryFermatCore.fermat_factor_below pp z2 zc small pd with hh|hh|hh|hh
  · exact (z5 hh).elim
  · subst p
    exact (h9 ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left
      (((show 9∣17+1 by decide).trans hdiv).trans (component_dvd h hz)))).elim
  · subst p
    have m43 := odd_mem h hz (by decide : Nat.Prime 43) (by decide) ((show 43∣257+1 by decide).trans hdiv)
    have h43 := ((Nat.prime_of_mem_primeFactors m43).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors m43))
    by_cases e43 : Even (n.factorization 43)
    · exact ⟨43,by decide,by decide,h43,e43,Or.inr (Or.inl ⟨rfl,Or.inr rfl⟩)⟩
    have d43 := succ_dvd (Nat.not_even_iff_odd.mp e43)
    have m11 := odd_mem h m43 (by decide : Nat.Prime 11) (by decide) ((show 11∣43+1 by decide).trans d43)
    have e11 : Even (n.factorization 11) := by
      by_contra ne
      exact h9 (collision h m11 hz (by decide) (source (by decide) (Nat.not_even_iff_odd.mp ne)) (source zc ze))
    exact ⟨11,by decide,by decide,((Nat.prime_of_mem_primeFactors m11).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors m11)),e11,Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩)⟩
  · subst p
    have m107 := odd_mem h hz (by decide : Nat.Prime 107) (by decide) ((show 107∣641+1 by decide).trans hdiv)
    have e107 : Even (n.factorization 107) := by
      by_contra ne
      exact h9 (collision h m107 hz (by decide) (source (by decide) (Nat.not_even_iff_odd.mp ne)) (source zc ze))
    exact ⟨107,by decide,by decide,((Nat.prime_of_mem_primeFactors m107).factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors m107)),e107,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩

#print axioms fermat_alternative
#print axioms second_even_prime
end UnitaryFermatMultiplicity
