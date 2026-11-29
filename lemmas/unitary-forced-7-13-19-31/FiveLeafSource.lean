import EvenFiveSourceBalance
import FiveLeafTable

namespace FiveLeafProduct
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem odd_period_excludes {p m L : ℕ} (pp : p.Prime) (p2 : p≠2)
    (odd : Odd L) (one : (16:ZMod p)^L=1) (four : 4∣m) : ¬p∣2^m+1 := by
  rintro dvd
  obtain ⟨k,rfl⟩ := four
  have neg : (2:ZMod p)^(4*k)= -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  have inter : (16:ZMod p)^k= -1 := by
    rw [pow_mul] at neg;norm_num at neg;exact neg
  have bad := congrArg (fun v : ZMod p => v^L) inter
  rw [←pow_mul,Nat.mul_comm,pow_mul,one,one_pow,odd.neg_pow,one_pow] at bad
  have z : ((2:ℕ):ZMod p)=0 := by push_cast;linear_combination bad
  exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp z))

theorem large_parent_of_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    12≤padicValNat 2 n ∧ ∀ p∈EvenFiveSource.simple n, 3∣p+1 → 257≤p := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,s2,s3,_,_,s6,_,_⟩ := facts hP (hK5 _) E
  obtain ⟨p,t,pp,pr,_,pd,p9,_,_,_,_,_,_,_⟩ := EvenFiveCompanion.companion h hs four
  have pm := s2 p pp (by omega) (by simp only [Finset.mem_singleton]; omega) pd
  have high : 257≤p := by
    by_contra! small
    have list : p=17 ∨ p=41 ∨ p=65 ∨ p=89 ∨ p=113 ∨ p=137 ∨ p=161 ∨ p=185 ∨ p=209 ∨ p=233 := by omega
    rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p9 (by decide)
    · exact odd_period_excludes pp (by decide) (by decide : Odd 5) (by decide +kernel) four pd
    · exact (by norm_num : ¬Nat.Prime 65) pp
    · exact odd_period_excludes pp (by decide) (by decide : Odd 11) (by decide +kernel) four pd
    · exact odd_period_excludes pp (by decide) (by decide : Odd 7) (by decide +kernel) four pd
    · exact odd_period_excludes pp (by decide) (by decide : Odd 17) (by decide +kernel) four pd
    · exact (by norm_num : ¬Nat.Prime 161) pp
    · exact (by norm_num : ¬Nat.Prime 185) pp
    · exact (by norm_num : ¬Nat.Prime 209) pp
    · exact odd_period_excludes pp (by decide) (by decide : Odd 29) (by decide +kernel) four pd
  have mp := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at mp
  have no4 : padicValNat 2 n≠4 := by
    intro eq;rw [eq] at pd
    have cap := Nat.le_of_dvd (by decide : 0<2^4+1) pd
    omega
  have no8 : padicValNat 2 n≠8 := by
    intro eq
    have sd : 257∣2^(padicValNat 2 n)+1 := by rw [eq];decide
    have r := s2 257 (by norm_num) (by decide) (by decide) sd
    have child := s1 43 (by norm_num) (by decide) (by decide) _ r (by decide)
    have second := s1 11 (by norm_num) (by decide) (by decide) _ child (by decide)
    have eq' := s3 3 Nat.prime_three (by decide) (by decide) 257 r 11 second (by decide) (by decide)
    contradiction
  refine ⟨by omega,?_⟩
  intro q qm three
  have same := s3 3 Nat.prime_three (by decide) (by decide) q qm p pm three (by omega)
  omega

end FiveLeafProduct
