import OddFiveDivisorCount
namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem order_dvd_pred {b p : ℕ} (pp : p.Prime) (bp : ¬p∣b) :
    orderOf (b:ZMod p) ∣ p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  have nonzero : (b:ZMod p)≠0 := fun eq => bp ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have hu := pow_card_eq_one (x:=Units.mk0 (b:ZMod p) nonzero)
  have z := congrArg (fun a : (ZMod p)ˣ => (a:ZMod p)) hu
  apply orderOf_dvd_of_pow_eq_one
  simpa [ZMod.card_units_eq_totient,Nat.totient_prime pp] using z

private theorem source_residue {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (p5 : p≠5)
    (seed : p∣2^(padicValNat 2 n)+1 ∨ p∣5^(n.factorization 5)+1) :
    n.factorization p=1 ∧ 3∣p-1 := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,s2,_,_,_,_,s7,s8⟩ := facts hP (hK5 _) E
  have h5 : p∉({5}:Finset ℕ) := by simpa using p5
  have mem := seed.elim (s2 p pp p2 h5) (fun hd => s7 p pp p2 h5 (by simpa only [Nat.add_comm 1] using hd))
  have pm := Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1
  have pos := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have d3 : 3∣1+5^(n.factorization 5) := (show 3∣5+1 by decide).trans
    (by simpa [Nat.add_comm] using he.nat_add_dvd_pow_add_pow 5 1)
  have n3 := s8 3 Nat.prime_three (by decide) (by decide) d3 p mem
  have notp : ¬3∣p := fun hv => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hv).symm
  refine ⟨?_,by omega⟩
  by_contra! ne
  exact p5 ((hs p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)

/-- Every nontrivial divisor d in the five-seed forces a simple prime
equal to one modulo 6d. -/
theorem five_progression {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (seeds : PrimitiveSeeds 5 (n.factorization 5)) (hd : d∣n.factorization 5) (big : 1<d) :
    ∃ p : ℕ, p.Prime ∧ p∣5^(n.factorization 5)+1 ∧ n.factorization p=1 ∧
      orderOf (5:ZMod p)=2*d ∧ 6*d ∣ p-1 ∧ 6*d+1 ≤ p := by
  obtain ⟨p,pp,p2,pseed,ord⟩ := seeds d hd
  push_cast at ord
  have en : n.factorization 5≠0 := by have := Nat.odd_iff.mp he; omega
  have p5 : p≠5 := by rintro rfl; have := dvd_pow_self 5 en; omega
  have p3 : p≠3 := by
    rintro rfl
    have div := orderOf_dvd_of_pow_eq_one (show (5:ZMod 3)^2=1 by decide)
    rw [ord] at div
    have := Nat.le_of_dvd (by decide : 0<2) div
    omega
  obtain ⟨one,dv3⟩ := source_residue h hs he pp p2 p3 p5 (Or.inr pseed)
  have dd := order_dvd_pred (b:=5) pp (fun pd => p5 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp pd))
  push_cast at dd
  rw [ord] at dd
  have d3 : 3∣5^(n.factorization 5)+1 := (show 3∣5+1 by decide).trans
    (by simpa using he.nat_add_dvd_pow_add_pow 5 1)
  obtain ⟨_,_,_,_,_,cop,_⟩ := seed_coprimality h hs he
  have c : Nat.Coprime 3 (2*d) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro h3
    rcases Nat.prime_three.dvd_mul.mp h3 with hh|hh
    · omega
    · exact Nat.prime_three.not_dvd_one (cop ▸ Nat.dvd_gcd (hh.trans hd) d3))
  have full : 6*d∣p-1 := by simpa only [← Nat.mul_assoc] using c.mul_dvd_of_dvd_of_dvd dv3 dd
  have bound := Nat.le_of_dvd (show 0<p-1 by have := pp.two_le; omega) full
  exact ⟨p,pp,pseed,one,ord,full,by omega⟩

/-- In the binary seed an exact order of 2d for four lifts to 4d for two. -/
theorem four_progression {n t d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : Odd (n.factorization 5))
    (hm : padicValNat 2 n=2*t) (seeds : PrimitiveSeeds 4 t) (hd : d∣t) (big : 1<d) :
    ∃ p : ℕ, p.Prime ∧ p∣4^t+1 ∧ n.factorization p=1 ∧
      orderOf (2:ZMod p)=4*d ∧ Nat.lcm 3 (4*d) ∣ p-1 := by
  obtain ⟨p,pp,p2,pseed,ord⟩ := seeds d hd
  push_cast at ord
  have sq : (2:ZMod p)^2=4 := by norm_num
  have di := orderOf_pow_dvd (x:=(2:ZMod p)) 2
  rw [sq,ord] at di
  have par : 2∣orderOf (2:ZMod p) := (dvd_mul_right 2 d).trans di
  have hx := orderOf_pow_of_dvd (x:=(2:ZMod p)) (by decide : (2:ℕ)≠0) par
  rw [sq,ord] at hx
  have lift : orderOf (2:ZMod p)=4*d := by omega
  have dp := order_dvd_pred (b:=2) pp (fun pd => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp pd))
  push_cast at dp
  rw [lift] at dp
  have large := Nat.le_of_dvd (show 0<p-1 by have := pp.two_le; omega) dp
  have not3 : p≠3 := by omega
  have not5 : p≠5 := by omega
  obtain ⟨one,dv3⟩ := source_residue h hs he pp p2 not3 not5
    (Or.inl (by rw [hm,pow_mul]; exact pseed))
  exact ⟨p,pp,pseed,one,lift,Nat.lcm_dvd dv3 dp⟩

#print axioms five_progression
#print axioms four_progression
end OddFiveSeeds
