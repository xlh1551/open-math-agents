import FiveForced41M163High
import FiveForced41M241High
import FiveForced41M313High
import FiveForced41M373High
import FiveForced41M577High
import FiveForced41M607High
import FiveForced53M211High
import FiveForced53M241High
import FiveForced53M271High
import FiveForced53M211Low
import FiveForced53M271Low
import FiveForced53M313Low
import FiveForced53M313High
namespace FiveForcedAbundance
open FiveNoFive Finset
theorem shape41 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,41,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    163∣n ∧ 241∣n ∧ 313∣n ∧ 373∣n ∧ 577∣n ∧ 607∣n :=
  ⟨FiveForced41M163High.forced D shape big h13,
   FiveForced41M241High.forced D shape big h13,
   FiveForced41M313High.forced D shape big h13,
   FiveForced41M373High.forced D shape big h13,
   FiveForced41M577High.forced D shape big h13,
   FiveForced41M607High.forced D shape big h13⟩

theorem shape53 {n : ℕ} {S : Finset ℕ} (D : Data n S) (shape : S={11,17,19,53,79})
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) : 211∣n ∧ 271∣n ∧ 313∣n := by
  by_cases h : n.factorization 11=2
  · exact ⟨FiveForced53M211Low.forced D shape big h13 h,
           FiveForced53M271Low.forced D shape big h13 h,
           FiveForced53M313Low.forced D shape big h13 h⟩
  · have mem : 11∈S := shape ▸ (by decide)
    have ev := all_repeated_even D mem
    have lo := ((by norm_num1 : Nat.Prime 11).pow_dvd_iff_le_factorization D.perfect.2.ne').mp ((D.repeated 11).mp mem).2.2
    have g : 4≤n.factorization 11 := by omega
    exact ⟨FiveForced53M211High.forced D shape big h13 g,
           FiveForced53M271High.forced D shape big h13 g,
           FiveForced53M313High.forced D shape big h13 g⟩

theorem uniform {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) : 271∣n ∧ 313∣n := by
  rcases D.shape with s|s
  · have hit := forced541_of_41 D s big h13
    exact ⟨ordinary_successor D (by norm_num1 : Nat.Prime 541) (by decide) (outside_actual D (by decide)) hit (by norm_num1) (by decide) (by decide), (shape41 D s big h13).2.2.1⟩
  · exact (shape53 D s big h13).2

theorem parent157 {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pm : p∈n.primeFactors) :
    157∣1+p^n.factorization p ↔ p=313 := by
  have dp := (uniform D big h13).2
  have pr : Nat.Prime 313 := by norm_num1
  have simple313 := simple D pr (by decide) dp (outside_actual D (by decide))
  have hit : 157∣1+313^n.factorization 313 := by rw [simple313];decide
  refine ⟨fun dv => ?_, fun h => h ▸ hit⟩
  by_contra ne
  exact separated D pm (Nat.mem_primeFactors.mpr ⟨pr,dp,D.perfect.2.ne'⟩) ne (by norm_num1 : Nat.Prime 157) (by decide) (outside_actual D (by decide)) dv hit

private theorem forbidden {n p t r : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (mem : p∈S) (ne : p≠313) (per : p^t ≡ 1 [MOD 157]) (hit : 157∣1+p^r) :
    n.factorization p%t≠r := by
  intro eq
  let e := n.factorization p
  have pm := (D.repeated p).mp mem
  have pn : p∣n := dvd_trans (dvd_pow_self p (by decide : 2≠0)) pm.2.2
  have calcPow : p^e ≡ p^r [MOD 157] := calc
    p^e = p^(e%t)*(p^t)^(e/t) := by conv_lhs => rw [←Nat.mod_add_div e t,pow_add,pow_mul]
    _ ≡ p^(e%t)*1^(e/t) [MOD 157] := (Nat.ModEq.refl _).mul (per.pow _)
    _ = p^r := by simp [e,eq]
  have dv := Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.refl 1 |>.add calcPow).trans (Nat.modEq_zero_iff_dvd.mpr hit))
  exact ne ((parent157 D big h13 (Nat.mem_primeFactors.mpr ⟨pm.1,pn,D.perfect.2.ne'⟩)).mp dv)

theorem exponent_residues {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) : n.factorization 79%52≠26 ∧
      (41∈S → n.factorization 41%52≠26) ∧ (53∈S → n.factorization 53%156≠78) := by
  have mem : 79∈S := by rcases D.shape with s|s <;> rw [s] <;> decide
  exact ⟨forbidden D big h13 mem (by decide) (by decide +kernel) (by decide +kernel),
    fun hm => forbidden D big h13 hm (by decide) (by decide +kernel) (by decide +kernel),
    fun hm => forbidden D big h13 hm (by decide) (by decide +kernel) (by decide +kernel)⟩
end FiveForcedAbundance
#print axioms FiveForcedAbundance.shape41
#print axioms FiveForcedAbundance.shape53
#print axioms FiveForcedAbundance.uniform
#print axioms FiveForcedAbundance.parent157
#print axioms FiveForcedAbundance.exponent_residues
