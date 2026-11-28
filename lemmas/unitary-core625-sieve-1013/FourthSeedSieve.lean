import FourthSourceResult
import UnitaryAurifeuillean
/-! Fixed 5⁴ with m=v₂(n) at least 128 and equal to 2 modulo 4. The explicit divisors in
`five_witnesses` were obtained from FactorDB. Only their exact divisibility and residues are used. -/
namespace UnitaryFourthFree.Seed
theorem even_root {q m : ℕ} (hq : q%2=1) (hd : q ∣ m) (hm : m%4=2) : 4^q+1 ∣ 2^m+1 := by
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

theorem square_prime {p k : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ 2^(2*k)+1) : p%4=1 := by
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

theorem all_seed_primes {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (hm : 128 ≤ padicValNat 2 n) (h4 : padicValNat 2 n % 4=2)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ 2^padicValNat 2 n+1) : p=5 ∨ p%12=1 := by
  by_cases h5 : p=5
  · exact Or.inl h5
  right
  let m := padicValNat 2 n
  have m2 : m=2*(m/2) := by dsimp [m]; omega
  change p ∣ 2^m+1 at hd
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have hev := dvd_pow_self 2 hm0
  have p2 : p ≠ 2 := by rintro rfl; omega
  have p4 := square_prime hp p2 (m2 ▸ hd)
  obtain ⟨hpp,_,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hs
  obtain ⟨_,s2,_⟩ := UnitaryCheckedBase.facts hpp (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 _) E
  have pm := s2 p hp p2 (by simpa using h5) hd
  have pn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp pm).1)
  obtain ⟨_,_,_,_,⟨q,hl,_,unique⟩⟩ := UnitaryFourthFree.Frontier.source_in_n h hs he hm h4
  have h3 : ¬ p%3=2 := by
    intro hh
    obtain rfl := unique p hp pn p2 h5 hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> omega
  have h3' : ¬3 ∣ p := by
    intro hh
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hh
    omega
  omega

theorem good_divisor {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (hm : 128 ≤ padicValNat 2 n) (h4 : padicValNat 2 n % 4=2)
    (hd : b ∣ 2^padicValNat 2 n+1) (h5 : ¬5∣b) : b%3 ≠ 2 := by
  intro hb
  obtain ⟨p, hp, hpb, hp3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 b hb
  rcases all_seed_primes h hs he hm h4 hp (hpb.trans hd) with hh|hh
  · exact h5 (hh ▸ hpb)
  · omega

theorem five_witnesses : ∀ q ∈ ([601,683,811,977,1009] : List ℕ),
    ∃ d : ℕ, d ∣ 4^q+1 ∧ d%3=2 ∧ ¬5∣d := by
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact ⟨322191336498946329196503049475322564558677154558189688098324958943433876457693205092709, by decide +kernel⟩
  · exact ⟨4247404264818657138999305956174050798533446150193040233, by decide +kernel⟩
  · exact ⟨5336381, by decide +kernel⟩
  · exact ⟨415313933724293297909, by decide +kernel⟩
  · exact ⟨1291942943772106529500099325194662891337468227487983754043873, by decide +kernel⟩

theorem eleven_sieve_exceptions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (hm : 128 ≤ padicValNat 2 n) (h4 : padicValNat 2 n % 4=2) :
    ∀ q ∈ ([601,653,683,751,811,821,967,977,983,991,1009] : List ℕ), ¬q ∣ padicValNat 2 n := by
  intro q hq hd
  by_cases old : q ∈ ([653,751,821,967,983,991] : List ℕ)
  · exact UnitaryResidues.six_sieve_exceptions h hs h4 q old hd
  have mem : q ∈ ([601,683,811,977,1009] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq old ⊢
    omega
  obtain ⟨d,hpow,d3,d5⟩ := five_witnesses q mem
  have oddq : q%2=1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  exact good_divisor h hs he hm h4 (hpow.trans (even_root oddq hd h4)) d5 d3

#print axioms all_seed_primes
#print axioms good_divisor
#print axioms five_witnesses
#print axioms eleven_sieve_exceptions
end UnitaryFourthFree.Seed
