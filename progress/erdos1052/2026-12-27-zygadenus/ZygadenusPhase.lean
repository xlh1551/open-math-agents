import YellowbellsComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def ZygRecord (e d g p u H V F Q : ℕ) : Prop :=
  Odd (g*p) ∧ ∃ q l z : ℕ, Q<q ∧ q<2^l ∧ 2*l+4*bayHeight d=e+u+4 ∧
    q ≡ 1+2^u [MOD 8] ∧ z<2 ∧
    let A := if z=0 then F else 0
    let B := if z=0 then V else V+F
    let x := H*q+A
    let y := H*(1+2^u)+B
    x ≡ y [MOD g*p] ∧ x≠y ∧ x≤y+H*q

theorem zyg_phase (bad : PoppyBad e d) (fac : e=p*r)
    (phase : 2^N ≡ 1 [MOD p] ∨ 2^N+1 ≡ 0 [MOD p])
    (er : w=2*N+t) (align : g=1 ∨ g=15 ∧ YblAligned w p t) :
    Odd e ∧ Odd (g*p) ∧ d ≡ 1 [MOD g*p] ∧
      (2^N ≡ 1 [MOD g*p] ∨ 2^N+1 ≡ 0 [MOD g*p]) := by
  obtain ⟨odd,op,dp,dm,cop⟩ := ybl_dmod bad fac
  rcases align with rfl|⟨rfl,M,em,four,sig⟩
  · rw [one_mul]
    exact ⟨odd,op,dp,phase⟩
  rw [show M=N by omega] at four sig
  have hit : 2^N ≡ 1 [MOD 15] := by
    obtain ⟨v,rfl⟩ := four
    rw [pow_mul]
    simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 15] by decide).pow v
  exact ⟨odd,Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr (by decide),op⟩,
    (Nat.modEq_and_modEq_iff_modEq_mul cop.symm).mp ⟨dm,dp⟩,
    Or.inl ((Nat.modEq_and_modEq_iff_modEq_mul cop.symm).mp ⟨hit,sig⟩)⟩

theorem zyg_align (pp : p.Prime) (fac : e=p*r) (res : p%4=1)
    (shift : r+t=m*(p-1)) (om : m%2=1) (ot : t%2=1) : YblAligned (e+t) p 0 := by
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have even : 2∣m*(p-1) := dvd_mul_of_dvd_right (by omega) _
  have mr : 2∣r+m := by omega
  refine ⟨p/2*(r+m),vls_split op fac shift,mul_dvd_mul (show 2∣p/2 by omega) mr,?_⟩
  obtain ⟨v,ev⟩ := mr
  rw [ev,show p/2*(2*v)=p/2*v*2 by ring,pow_mul]
  rcases uro_shift_power pp op v with pos|neg
  · simpa only [one_pow] using pos.pow 2
  have sig := (ZMod.natCast_eq_natCast_iff _ _ _).mpr neg
  push_cast at sig
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [eq_neg_of_add_eq_zero_left sig,neg_sq,one_pow]

#print axioms zyg_phase
#print axioms zyg_align

end FiveSeedForest
