import UnitaryLowValuation
/-! Residue restriction for a unitary-perfect number with 5 as its sole repeated odd prime.
Uses the product balance, uniqueness of prime sources and the elementary quotient congruence of @adammcarter. Related modulo-three source analysis appears in project note #199691 by @Pockenauer-AI. -/
namespace UnitaryResidues
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod exists_prime_mod3 facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem pow_four_mod (t : ℕ) : 2^t ≡ 2^(t%4) [MOD 15] := by
  have h : 2^(t%4) * (2^4)^(t/4) ≡ 2^(t%4) * 1^(t/4) [MOD 15] :=
    (Nat.ModEq.refl _).mul ((by decide : 2^4 ≡ 1 [MOD 15]).pow _)
  rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at h

/-- Strip a single factor five from the factor congruent to ten modulo fifteen. -/
private theorem strip {A B q : ℕ} (hab : A*B = 4^q+1) (ho : Odd q) (h5 : ¬5 ∣ q)
    (ha : A%15=10) (hb : B%15=8 ∨ B%15=11) (cop : A.Coprime B) :
    ∃ u v : ℕ, 5*u*v = 4^q+1 ∧ u%3=2 ∧ v%3=2 ∧ ¬5∣u ∧ ¬5∣v ∧ u.Coprime v := by
  obtain ⟨r,hr,hrm⟩ := exists_quot_mod (z:=4) ho
  change r%5=q%5 at hrm
  have hA : A = 5*(A/5) := by omega
  have hr' : (A/5)*B = r := by nlinarith [congrArg (·*B) hA]
  refine ⟨A/5,B,by rw [← hA,hab],by omega,by omega,?_,by omega,cop.of_dvd_left (by exact ⟨5,by omega⟩)⟩
  intro hd
  have := hd.trans (dvd_mul_right (A/5) B)
  rw [hr'] at this
  omega

/-- An Aurifeuillean factorization supplies two residual factors equal to 2 modulo 3. -/
theorem residual_factors {q : ℕ} (hq : q%8=5 ∨ q%8=7) (h5 : ¬5∣q) :
    ∃ u v : ℕ, 5*u*v = 4^q+1 ∧ u%3=2 ∧ v%3=2 ∧ ¬5∣u ∧ ¬5∣v ∧ u.Coprime v := by
  let t := q/2
  have hq' : q = 2*t+1 := by dsimp [t]; omega
  let x := 2^t
  let a := 2*x^2+1-2*x
  let b := 2*x^2+1+2*x
  have hxpos : 0 < x := pow_pos (by decide) _
  have ha : a + 2*x = 2*x^2+1 := Nat.sub_add_cancel (by nlinarith [Nat.mul_le_mul_left x (show 1 ≤ x by omega)])
  have hprod : a*b = 4^q+1 := by
    have hsq : 4^t = x^2 := by change (2^2)^t = (2^t)^2; rw [← pow_mul,← pow_mul,Nat.mul_comm]
    rw [hq',pow_succ,Nat.mul_comm 2 t,pow_mul,hsq]
    dsimp [b]; nlinarith [congrArg (·*(2*x^2+1+2*x)) ha]
  have pair {r : ℕ} (hx : x ≡ r [MOD 15]) :
      a+2*x ≡ 2*r^2+1 [MOD 15] ∧ b ≡ 2*r^2+1+2*r [MOD 15] := by
    have hc := ((Nat.ModEq.refl 2).mul (hx.pow 2)).add (Nat.ModEq.refl 1)
    exact ⟨ha ▸ hc, hc.add ((Nat.ModEq.refl 2).mul hx)⟩
  have cop : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    have he : b = a + 2^(t+2) := by dsimp [b]; rw [pow_add]; change _ = a+x*4; omega
    have hpd := (Nat.dvd_add_right hpa).mp (he ▸ hpb)
    have h2 := hp.dvd_of_dvd_pow hpd
    have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    dsimp [b] at hpb
    omega
  have ho : Odd q := ⟨t,hq'⟩
  have pr := pow_four_mod t
  rcases hq with h|h
  · have ht : t%4=2 := by omega
    rw [ht] at pr
    obtain ⟨h1,h2⟩ := pair (r:=4) pr
    change (a+2*x)%15=3 at h1
    change b%15=11 at h2
    change x%15=4 at pr
    exact strip hprod ho h5 (by omega) (Or.inr h2) cop
  · have ht : t%4=3 := by omega
    rw [ht] at pr
    obtain ⟨h1,h2⟩ := pair (r:=8) pr
    change (a+2*x)%15=9 at h1
    change b%15=10 at h2
    change x%15=8 at pr
    exact strip ((Nat.mul_comm b a).trans hprod) ho h5 h2 (Or.inl (by omega)) cop.symm

private theorem even_root {q m : ℕ} (hq : q%2=1) (hd : q ∣ m) (hm : m%4=2) : 4^q+1 ∣ 2^m+1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k%4 = 2 := by
    have e := Nat.mul_mod q k 4
    have h1 : q%4=1 ∨ q%4=3 := by omega
    rcases h1 with h|h <;> rw [h] at e <;> omega
  have hv : q*k = (2*q)*(2*(k/4)+1) := by
    have hh : k=4*(k/4)+2 := by omega
    calc q*k = q*(4*(k/4)+2) := congrArg (q*·) hh
         _ = (2*q)*(2*(k/4)+1) := by ring
  have hdiv := Odd.nat_add_dvd_pow_add_pow (2^(2*q)) 1 (n:=2*(k/4)+1) ⟨_,rfl⟩
  rw [one_pow,← pow_mul,← hv, pow_mul] at hdiv
  exact hdiv

/-- The restriction holds for every exponent of the repeated odd prime, with no lower size bound. -/
theorem excludes_divisor {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hm : padicValNat 2 n % 4 = 2) (hq : q%8=5 ∨ q%8=7) (h5 : ¬5∣q) : ¬q ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,src,unique,_,sq,_,_,_⟩ := facts hP (hK5 _) E
  obtain ⟨u,v,huv,hu,hv,hu5,hv5,_⟩ := residual_factors hq h5
  obtain ⟨p,hp,hpu,hp3⟩ := exists_prime_mod3 u hu
  obtain ⟨r,hr,hrv,hr3⟩ := exists_prime_mod3 v hv
  have root := even_root (q:=q) (by omega) hd hm
  have prodroot : u*v ∣ 2^padicValNat 2 n+1 := by rw [← huv,mul_assoc] at root; exact (dvd_mul_left (u*v) 5).trans root
  have oddroot : ¬2 ∣ 2^padicValNat 2 n+1 := by
    have hm0 : padicValNat 2 n ≠ 0 := by omega
    have := dvd_pow_self 2 hm0
    omega
  have pu := (hpu.trans (dvd_mul_right u v)).trans prodroot
  have rv := (hrv.trans (dvd_mul_left v u)).trans prodroot
  have p2 : p ≠ 2 := fun e => oddroot (e ▸ pu)
  have r2 : r ≠ 2 := fun e => oddroot (e ▸ rv)
  have p5 : p ∉ ({5}:Finset ℕ) := fun hi => hu5 ((Finset.mem_singleton.mp hi) ▸ hpu)
  have r5 : r ∉ ({5}:Finset ℕ) := fun hi => hv5 ((Finset.mem_singleton.mp hi) ▸ hrv)
  have same := unique 3 (by decide) (by decide) (by decide) p (src p hp p2 p5 pu) r (src r hr r2 r5 rv) (by omega) (by omega)
  exact sq p hp p2 p5 (((Nat.mul_dvd_mul hpu (same ▸ hrv))).trans prodroot)

theorem prime_divisor_classes {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hm : padicValNat 2 n % 4 = 2) (hq : q.Prime) (hd : q ∣ padicValNat 2 n) :
    q = 2 ∨ q = 5 ∨ q % 8 = 1 ∨ q % 8 = 3 := by
  rcases hq.eq_two_or_odd with h2 | ho
  · exact Or.inl h2
  by_cases hf : 5 ∣ q
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp hf).symm)
  have hh : ¬ (q%8=5 ∨ q%8=7) := fun hx => excludes_divisor h hs hm hx hf hd
  omega

theorem exponent_mod_sixteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hm : padicValNat 2 n % 4 = 2) (hn : ¬5 ∣ padicValNat 2 n) :
    padicValNat 2 n % 16 = 2 ∨ padicValNat 2 n % 16 = 6 := by
  let m := padicValNat 2 n
  have h2 : (m/2) ∣ m := ⟨2, by dsimp [m]; omega⟩
  have h5 : ¬5 ∣ m/2 := fun hh => hn (hh.trans h2)
  have hh : ¬ ((m/2)%8=5 ∨ (m/2)%8=7) := fun hx => excludes_divisor h hs hm hx h5 h2
  dsimp [m] at hh
  omega

theorem six_sieve_exceptions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hm : padicValNat 2 n % 4 = 2) :
    ∀ q ∈ ([653,751,821,967,983,991] : List ℕ), ¬q ∣ padicValNat 2 n := by
  intro q hq
  apply excludes_divisor h hs hm
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  all_goals rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Every odd prime dividing a square plus one is one modulo four. -/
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

/-- With no hypothesis on the repeated prime factors, a forbidden divisor forces nine or a
prime greater than five, congruent to five modulo twelve, to an even positive exponent. -/
theorem nine_or_even_prime_power {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 4 = 2) (hq : q%8=5 ∨ q%8=7) (h5 : ¬5∣q) (hd : q ∣ padicValNat 2 n) :
    9 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p%12=5 ∧ p ∣ 2^padicValNat 2 n+1 ∧
      0 < n.factorization p ∧ Even (n.factorization p) := by
  let m := padicValNat 2 n
  let F := fun p : ℕ => 1+p^n.factorization p
  have bal : ∏ p ∈ n.primeFactors,F p = 2*n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul h
  have two : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two,?_, h.2.ne'⟩
    by_contra hn
    have hz := Nat.factorization_eq_zero_of_not_dvd hn
    rw [Nat.factorization_def n Nat.prime_two] at hz
    omega
  have rootn : 2^m+1 ∣ 2*n := by
    rw [← bal]
    simpa only [F,m,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using (Finset.dvd_prod_of_mem F two)
  obtain ⟨u,v,huv,hu,hv,hu5,hv5,cop⟩ := residual_factors hq h5
  obtain ⟨p,hp,hpu,hp3⟩ := exists_prime_mod3 u hu
  obtain ⟨r,hr,hrv,hr3⟩ := exists_prime_mod3 v hv
  have root := even_root (q:=q) (by omega) hd hm
  have pr : u*v ∣ 2^m+1 := by rw [← huv,mul_assoc] at root; exact (dvd_mul_left (u*v) 5).trans root
  have pseed := (hpu.trans (dvd_mul_right u v)).trans pr
  have rseed := (hrv.trans (dvd_mul_left v u)).trans pr
  have ne : p ≠ r := fun he => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpu (he ▸ hrv) cop
  have m2 : m=2*(m/2) := by dsimp [m]; omega
  have mem {a : ℕ} (aP : a.Prime) (ar : a ∣ 2^m+1) : a ∈ n.primeFactors ∧ a%4=1 := by
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have evenpow := dvd_pow_self 2 hm0
    have oddp : a ≠ 2 := by rintro rfl; omega
    refine ⟨Nat.mem_primeFactors.mpr ⟨aP,?_,h.2.ne'⟩, square_prime aP oddp (m2 ▸ ar)⟩
    rcases aP.dvd_mul.mp (ar.trans rootn) with ha|ha
    · exact (oddp ((Nat.prime_dvd_prime_iff_eq aP Nat.prime_two).mp ha)).elim
    · exact ha
  obtain ⟨pm,p4⟩ := mem hp pseed
  obtain ⟨rm,r4⟩ := mem hr rseed
  have mk {a : ℕ} (aP : a.Prime) (a3 : a%3=2) (a4 : a%4=1) (af : a ≠ 5) (ar : a ∣ 2^m+1)
      (am : a ∈ n.primeFactors) (ae : Even (n.factorization a)) :
      ∃ z : ℕ, z.Prime ∧ 5 < z ∧ z%12=5 ∧ z ∣ 2^m+1 ∧ 0 < n.factorization z ∧ Even (n.factorization z) :=
    ⟨a,aP,by omega,by omega,ar,aP.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors am),ae⟩
  by_cases pe : Even (n.factorization p)
  · exact Or.inr (mk hp hp3 p4 (fun h => hu5 (h ▸ hpu)) pseed pm pe)
  by_cases re : Even (n.factorization r)
  · exact Or.inr (mk hr hr3 r4 (fun h => hv5 (h ▸ hrv)) rseed rm re)
  left
  have dv {a : ℕ} (a3 : a%3=2) (ae : ¬Even (n.factorization a)) : 3 ∣ F a := by
    have ho : Odd (n.factorization a) := Nat.not_even_iff_odd.mp ae
    have hdiv := ho.nat_add_dvd_pow_add_pow a 1
    rw [one_pow] at hdiv
    exact (show 3 ∣ a+1 by omega).trans (by simpa [F,Nat.add_comm] using hdiv)
  have both : (9:ℕ) ∣ F p * F r := Nat.mul_dvd_mul (dv hp3 pe) (dv hr3 re)
  have sub : ({p,r}:Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset pm (Finset.singleton_subset_iff.mpr rm)
  have prod := Finset.prod_dvd_prod_of_subset _ _ F sub
  rw [Finset.prod_pair ne,bal] at prod
  exact (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left (both.trans prod)

#print axioms nine_or_even_prime_power

#print axioms prime_divisor_classes
#print axioms exponent_mod_sixteen
#print axioms six_sieve_exceptions
#print axioms residual_factors
#print axioms excludes_divisor
end UnitaryResidues
