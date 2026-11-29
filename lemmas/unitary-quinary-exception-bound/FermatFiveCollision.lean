import FermatExceptionBound
import FermatFiveCollisionPrimes

namespace FermatSuccessor
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem exact_residue {p h d e : ℕ} (pos : 0<d) (ord : orderOf (5:ZMod p)=d)
    (half : (5:ZMod p)^h= -1) (dvd : p∣5^e+1) : e ≡ h [MOD d] := by
  have neg : (5:ZMod p)^e= -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  have fin := orderOf_pos_iff.mp (ord ▸ pos : 0<orderOf (5:ZMod p))
  simpa only [ord] using fin.pow_eq_pow_iff_modEq.mp (neg.trans half.symm)

private theorem order1249 : orderOf (5:ZMod 1249)=624 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
  intro p hp hd
  rw [show 624=2^4*(3*13) by decide] at hd
  have mem : p=2 ∨ p=3 ∨ p=13 := by
    rcases hp.dvd_mul.mp hd with a|b
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow a))
    · rcases hp.dvd_mul.mp b with u|v
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp u))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp v))
  rcases mem with rfl|rfl|rfl <;> decide +kernel

private theorem order31249 : orderOf (5:ZMod 31249)=1736 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
  intro p hp hd
  rw [show 1736=2^3*(7*31) by decide] at hd
  have mem : p=2 ∨ p=7 ∨ p=31 := by
    rcases hp.dvd_mul.mp hd with a|b
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow a))
    · rcases hp.dvd_mul.mp b with u|v
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp u))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp v))
  rcases mem with rfl|rfl|rfl <;> decide +kernel

private theorem lift_odd {d e j : ℕ} (eq : e=d*(2*j+1)) : 5^d+1∣5^e+1 := by
  rw [eq,pow_mul]
  simpa only [one_pow] using (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (5^d) 1

/-- On the actual unitary-perfect leaf, neither of the first two arithmetically
possible terminals ever occurs, even at larger exponents. -/
theorem exclude_two_terminals {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (four : 4∣padicValNat 2 n) :
    ¬1249∣5^(n.factorization 5)+1 ∧ ¬31249∣5^(n.factorization 5)+1 := by
  let e := n.factorization 5
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,_,_,s6,s7,_⟩ := facts hP (hK5 _) E
  constructor
  · intro dv
    have r := exact_residue (by decide) order1249 (h:=312) (by decide +kernel) dv
    change e%624=312 at r
    have seed := (by decide : 17∣5^8+1).trans (lift_odd (e:=e) (j:=e/16) (by omega))
    have pm := s7 17 (by decide) (by decide) (by decide) (by simpa only [Nat.add_comm 1] using seed)
    exact s6 3 Nat.prime_three (by decide) (by decide) 17 pm (by decide)
  · intro dv
    have r := exact_residue (by decide) order31249 (h:=868) (by decide +kernel) dv
    change e%1736=868 at r
    have seed := (by decide : 59509429687890001∣5^28+1).trans (lift_odd (e:=e) (j:=e/56) (by omega))
    have pm := s7 _ prime59509429687890001 (by decide) (by decide) (by simpa only [Nat.add_comm 1] using seed)
    have child := s1 _ prime29754714843945001 (by decide) (by decide) _ pm (by decide)
    have leaf := s1 83 (by decide) (by decide) (by decide) _ child (by decide)
    obtain ⟨p,t,pp,pr,_,pd,_,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
    have root := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
    have eq := s3 3 Nat.prime_three (by decide) (by decide) 83 leaf p root (by decide) (by omega)
    omega

end FermatSuccessor
