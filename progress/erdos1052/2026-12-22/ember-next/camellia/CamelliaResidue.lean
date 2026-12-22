import CamelliaPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem camellia_mod (path : WattlePath d) : d%15=1 ∧ d%2=1 ∧ d%8≠3 := by
  induction path with
  | base => decide
  | @step p v x link phase _ _ _ ih =>
    have loop : 2^v ≡ 2 [MOD 15] := by
      rw [show v=1+4*(v/4) by omega,pow_add,pow_mul,pow_one]
      simpa using (((by decide : (2:ℕ)^4 ≡ 1 [MOD 15]).pow (v/4)).mul_left 2)
    have z := loop.mul_right x
    rw [←link] at z
    change (p+1)%15=(2*x)%15 at z
    by_cases one : v=1
    · rw [one,pow_one] at link;omega
    have div : 8∣p+1 := by
      rw [link];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3≤v by omega)) _
    omega

theorem camellia_residue (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    4*bayHeight d+Nat.log 2 e≤e+15 ∨
      (d.Prime ∧ WattlePath d ∧ 120*e∣d-1) := by
  intro e
  by_cases ok : 4*bayHeight d+Nat.log 2 e≤e+15
  · exact Or.inl ok
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have div : d∣2^e+1 := free.2.1
  have alt := camellia_candidate D free
  dsimp only at alt
  obtain ⟨_,dp,_,_,_,two,_⟩ := alt.resolve_left ok
  obtain ⟨F,m,_,val,_,mm,least,prime,_,h,_⟩ := camellia_decode D free
  have proper : d<2^e+1 := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) div) ?_
    intro eq
    exact free.2.2.1 (by rw [eq];exact camellia_three D)
  have dv : F.value∣2^e+1 := by rw [val];exact div
  rw [h] at ok
  have single := (camellia_odd F mm least odd dv (by rw [val];exact proper) (by omega)).1
  have path := wattle_path F prime mm single (nettle_value_large F mm least) odd dv
  rw [val] at path
  have mod := camellia_mod path
  have := violet_eight dp (by omega) odd div
  have one : 120∣d-1 := by omega
  have cop : Nat.Coprime 120 e := by
    rw [show 120=2^3*3*5 by decide,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,
      Nat.coprime_pow_left_iff (by decide : 0<3)]
    exact ⟨⟨Nat.prime_two.coprime_iff_not_dvd.mpr (by omega),
      Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)⟩,
      Nat.prime_five.coprime_iff_not_dvd.mpr (no_five_index D)⟩
  exact Or.inr ⟨dp,path,cop.mul_dvd_of_dvd_of_dvd one
    (dvd_trans (dvd_mul_left e 2) two)⟩

#print axioms camellia_mod
#print axioms camellia_residue

end FiveSeedForest
