import ZygophyllumNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zph_even_power {x : ℤ} (dv : (2:ℤ)∣x^m) : (2:ℤ)∣x := by
  have h := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow] at h
  exact Int.natAbs_dvd_natAbs.mp (Nat.prime_two.dvd_of_dvd_pow h)

theorem zph_even_seq {J W L : ℤ} (ml : 3≤m)
    (dl : (2:ℤ)∣L) (ds : (2:ℤ)∣sldSeq J W L m) : (2:ℤ)∣W := by
  have cast : ∀ a : ℤ, (a:ZMod 2)=0 ↔ (2:ℤ)∣a := by
    intro a
    simpa using (CharP.intCast_eq_zero_iff (ZMod 2) 2 a)
  have l0 := (cast L).mpr dl
  have s0 := (cast _).mpr ds
  have seq := sld_seq_cast (J:=J) (W:=W) (L:=L) (r:=2)
    (α:=(W:ZMod 2)) (β:=0) (add_zero _) (by rw [l0];ring) m
  rw [zero_pow (by omega : m≠0),add_zero,s0] at seq
  exact (cast _).mp (by by_contra hn;exact pow_ne_zero m hn seq.symm)

theorem zph_four_seq {J W L : ℤ} (ml : 3≤m) (dw : (2:ℤ)∣W)
    (dl : (2:ℤ)∣L) : (4:ℤ)∣sldSeq J W L m := by
  have even (i : ℕ) : (2:ℤ)∣sldSeq J W L i := by
    induction i using sld_induct with
    | zero => exact dvd_refl _
    | one => exact dw
    | step i _ _ =>
      rw [sld_seq_step]
      exact dvd_add (dvd_mul_of_dvd_left dw _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dl _) _)
  have eq : m=m-2+2 := by omega
  rw [eq,sld_seq_step]
  have product (a b : ℤ) (da : (2:ℤ)∣a) (db : (2:ℤ)∣b) : (4:ℤ)∣a*b :=
    mul_dvd_mul da db
  exact dvd_add (product _ _ dw (even _)) (product _ _ (dvd_mul_of_dvd_right dl _) (even _))

theorem zph_common {J W L : ℤ} (ml : 3≤m) (zero : zphY m J W L=0) :
    (2:ℤ)∣J ∧ (2:ℤ)∣W ∧ (2:ℤ)∣L := by
  unfold zphY at zero
  have dp : (2:ℤ)∣(-L)^m := by omega
  have dn := zph_even_power dp
  have dl : (2:ℤ)∣L := by omega
  have eight : (8:ℤ)∣(-L)^m :=
    dvd_trans (show (8:ℤ)∣(-L)^3 from pow_dvd_pow_of_dvd dn 3) (pow_dvd_pow _ ml)
  have ds : (2:ℤ)∣sldSeq J W L m := by omega
  have dw := zph_even_seq ml dl ds
  have four := zph_four_seq (J:=J) ml dw dl
  exact ⟨zph_even_power (m:=m) (by omega),dw,dl⟩

theorem zph_descend (ml : 3≤m) (n : ℕ) :
    ∀ J W L : ℤ, J.natAbs=n → J≠0 → zphY m J W L≠0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J W L size jn eq
    obtain ⟨⟨j,rfl⟩,⟨w,rfl⟩,⟨l,rfl⟩⟩ := zph_common ml eq
    rw [Int.natAbs_mul] at size
    change 2*j.natAbs=n at size
    have jp : j≠0 := by omega
    have pos := Int.natAbs_pos.mpr jp
    rw [zph_scale] at eq
    exact ih j.natAbs (by omega) j w l rfl jp
      ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by decide)))

theorem zph_nonzero {J W L : ℤ} (ml : 3≤m) (jn : J≠0) : zphY m J W L≠0 :=
  zph_descend ml _ J W L rfl jn

#print axioms zph_even_power
#print axioms zph_even_seq
#print axioms zph_four_seq
#print axioms zph_common
#print axioms zph_descend
#print axioms zph_nonzero

end FiveSeedForest
