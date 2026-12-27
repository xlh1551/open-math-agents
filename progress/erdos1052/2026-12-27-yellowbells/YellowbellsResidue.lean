import YellowbellsSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem ybl_eight (ou : u%2=1) (ot : t%2=1) (md : q ≡ 1+2^u [MOD 8])
    (high : C=2^u ∨ 3≤t) (s : ℕ) : uroLeft s t u q ≡ uroRight s t u C [MOD 8] := by
  rcases high with rfl|tt
  · have hit := xrh_eight (k:=t+u) md (by omega) (by omega) s
    simpa only [xrhLeft,xrhRight,uroLeft,uroRight,zero_add,pow_zero,one_mul,
      show (t+u)/2+1=t/2+(u+3)/2 by omega,pow_add 2 t u] using hit
  have pw (b : ℕ) (big : 3≤b) : 2^b ≡ 0 [MOD 8] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ big)
  have z := pw (t/2+(u+3)/2) (by omega)
  have w := (pw t tt).mul_right C
  rw [zero_mul] at w
  have right := w.add_left (1+2^u)
  rw [add_zero] at right
  have base := md.trans right.symm
  unfold uroLeft uroRight
  split
  · simpa only [zero_add] using z.add base
  simpa only [add_zero] using base.add z.symm

theorem ybl_residue (ou : u%2=1) (ot : t%2=1) (md : q ≡ 1+2^u [MOD 8])
    (kind : C=1 ∨ C=2^u) (op : Odd p) (hc : 0<c)
    (eq : uroRight s t u C+p*c=uroLeft s t u q) :
    2∣c ∧ ((C=2^u ∨ 3≤t) → 8∣c) ∧ (3≤u → p%4=1 → 6≤c) := by
  by_cases high : C=2^u ∨ 3≤t
  · have hit := ybl_eight ou ot md high s
    rw [←eq] at hit
    have cop : Nat.Coprime 8 p := (Nat.coprime_two_left.mpr op).pow_left 3
    have div := cop.dvd_of_dvd_mul_left (Nat.add_modEq_left_iff.mp hit)
    exact ⟨by omega,fun _ => div,by omega⟩
  have one := kind.resolve_right (by omega)
  subst C
  have shift : t=1 := by omega
  subst t
  have df : 2∣2^((u+3)/2) := dvd_pow_self _ (by omega)
  unfold Nat.ModEq at md
  unfold uroLeft uroRight at eq
  simp only [show 1/2=0 by decide,zero_add,pow_one,mul_one] at eq
  have even : 2∣p*c := by split at eq <;> omega
  have ec := (Nat.coprime_two_left.mpr op).dvd_of_dvd_mul_left even
  refine ⟨ec,fun h => (high h).elim,?_⟩
  intro du res
  have d8 : 8∣2^((u+3)/2) := pow_dvd_pow _ (show 3≤(u+3)/2 by omega)
  have pc : p*c%8=6 := by split at eq <;> omega
  have same : p*c ≡ c [MOD 8] := by
    obtain ⟨v,rfl⟩ := ec
    rw [←mul_assoc]
    exact (show p*2 ≡ 2 [MOD 8] by unfold Nat.ModEq;omega).mul_right v
  unfold Nat.ModEq at same
  omega

theorem ybl_fifteen (side : KalmiaSide e d j h u q C) (odd : Odd e)
    (dm : d ≡ 1 [MOD 15]) (er : e=2*N+t) (cop : p.Coprime 15)
    (eq : uroRight s t u C+p*c=uroLeft s t u q) (zero : s=0) (four : 4∣N) : 15∣c := by
  have sig : 2^N ≡ 1 [MOD 15] := by
    obtain ⟨v,rfl⟩ := four
    rw [pow_mul]
    simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 15] by decide).pow v
  subst s
  have hit : uroLeft 0 t u q ≡ uroRight 0 t u C [MOD 15] :=
    (uro_shift_mod side odd dm er).1 sig
  rw [←eq] at hit
  exact cop.symm.dvd_of_dvd_mul_left (Nat.add_modEq_left_iff.mp hit)

#print axioms ybl_eight
#print axioms ybl_residue
#print axioms ybl_fifteen

end FiveSeedForest
