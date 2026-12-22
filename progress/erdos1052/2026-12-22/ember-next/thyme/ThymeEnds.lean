import ThymeUnits

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {x y z t : ℤ}

theorem thyme_left (H : RoseState u q w x y) (oq : Odd q)
    (rev : (q:ℤ)^n*y ≡ -1 [ZMOD (2:ℤ)^u]) (id : (q:ℤ)*x-y=(2:ℤ)^w*z)
    (xa : x.natAbs<2^A) (zb : z.natAbs<2^B)
    (wp : 0<w) (lt : 2*w<u) (part : n=0 ∨ 3*w<u) (start : n=0 → y= -1) :
    min w (u-2*w)<(n+1)*(A+B-w)+(2*n+1)*A ∨ n=0 ∧ u=3*w ∧ x= -1 := by
  obtain ⟨t,tp,eq,norm⟩ := thyme_terminal H (by omega) oq id (le_refl w) (by omega)
  rw [show u-w-w=u-2*w by omega,Nat.sub_self,pow_zero,one_mul] at norm
  have lt := (thyme_size eq tp (fun h => H.left (h.symm ▸ dvd_zero _)) xa zb).2
  have init := thyme_mod (m:=min w (u-2*w)) rev id (by omega) (by omega)
  have hit := thyme_mod_left init (thyme_mod_norm eq norm (by omega) (by omega))
  rcases thyme_power tp (by exact ⟨n,rfl⟩) hit lt (by simpa using xa) with ok|unit
  · exact Or.inl ok.1
  exact Or.inr (thyme_left_unit rev id wp (by omega) part start eq norm unit)

theorem thyme_right (H : RoseState u q w x y) (oq : Odd q)
    (rev : (q:ℤ)^n*y ≡ -1 [ZMOD (2:ℤ)^u]) (id : (q:ℤ)*x-y=(2:ℤ)^w*z)
    (xa : x.natAbs<2^A) (zb : z.natAbs<2^B)
    (rp : 0<r) (lt : 3*r<u) (split : w=u-r) (len : L=A+B-r) :
    r<(n+1)*L+(2*n+3)*B ∧ (B=1 → r≤(n+1)*L) ∧
      (n=0 → B=2 → L=1 → r<6) := by
  obtain ⟨t,tp,eq,norm⟩ := thyme_terminal H (by omega) oq id (m:=r) (by omega) (by omega)
  rw [show u-w-r=0 by omega,show w-r=u-2*r by omega,pow_zero,one_mul] at norm
  have tl : t.natAbs<2^L := by
    rw [len]
    exact (thyme_size eq tp (fun h => H.left (h.symm ▸ dvd_zero _)) xa zb).2
  have init := thyme_mod (m:=r) rev id (by omega) (by omega)
  have hit : x*z ≡ -1 [ZMOD (2:ℤ)^r] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -1-x*z= -(1+x*z) by ring,eq]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have main := thyme_mod_right init (thyme_mod_norm (by rw [mul_comm z x];exact eq)
    (by rw [add_comm];exact norm) (le_refl r) (by omega)) hit
  have odd : Odd (2*n+3) := ⟨n+1,by omega⟩
  rcases thyme_power tp odd main tl zb with ⟨size,ub⟩|unit
  · refine ⟨size,?_,?_⟩
    · intro one
      rw [one] at zb
      have cmp := Nat.pow_le_pow_left (show z.natAbs≤1 by omega) (2*n+3)
      rw [one_pow] at cmp
      have ub' := ub.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cmp) _)
      rw [mul_one] at ub'
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      rw [mul_comm (n+1),pow_mul]
      have := Nat.pow_lt_pow_left tl (show n+1≠0 by omega)
      omega
    intro zero two one
    rw [zero,pow_one,show 2*0+3=3 by decide] at ub
    rw [one] at tl
    rw [two] at zb
    have := Nat.mul_le_mul (show t.natAbs≤1 by omega)
      (Nat.pow_le_pow_left (show z.natAbs≤3 by omega) 3)
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) bad
    omega
  exact False.elim (thyme_right_unit rev id rp lt split eq norm unit)

#print axioms thyme_left
#print axioms thyme_right

end FiveSeedForest
