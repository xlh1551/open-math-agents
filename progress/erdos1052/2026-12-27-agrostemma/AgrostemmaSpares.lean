import AgeratumConsecutive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

-- Reflect the offsets by a factorial shift, retaining the averaging at D.
theorem ags_spares {C D R t x : ℕ} (cp : 3≤C) (ht : 16≤t) (xx : x=2^(2*t))
    (cut : D=2^(16*C*C.factorial)) (cd : C≤D) (rr : R=4*D.factorial) (rx : R≤x)
    (smooth : 2*t*R.factorial*C*2^t≤x) :
    ∃ (w : ℕ) (S : Finset ℕ), 0<w ∧ 4*w≤R ∧ S⊆Icc w (C*x) ∧ S.card≤x/t ∧
      ∀n∈Icc w (C*x), n∉S →
        (∃ p : ℕ, p.Prime ∧ p≤R ∧ p∣n-w) ∨ (∃ p : ℕ, p.Prime ∧ R<p ∧ p≤x ∧ p∣n) := by
  have cpos : 0<C := by omega
  have tpos : 0<t := by omega
  obtain ⟨z,T,dv,thin,hit⟩ := agr_thin cpos cut cd (agr_upper C x t xx)
  let w := D.factorial-z%D.factorial
  let shift := R.factorial-w
  have zmod := Nat.mod_lt z (Nat.factorial_pos D)
  have wp : 0<w := Nat.sub_pos_of_lt zmod
  have wle : w≤D.factorial := Nat.sub_le _ _
  have wr : 4*w≤R := by omega
  have dr : D≤R := by
    have h := Nat.self_le_factorial D
    omega
  have shift_sum : shift+w=R.factorial := by
    exact Nat.sub_add_cancel (show w≤R.factorial from by
      have h := Nat.self_le_factorial R
      omega)
  have z_zero : z+w ≡ 0 [MOD D.factorial] := by
    have congruence := (Nat.mod_modEq z D.factorial).symm.add_right w
    rw [show z%D.factorial+w=D.factorial from by
      change z%D.factorial+(D.factorial-z%D.factorial)=D.factorial
      omega] at congruence
    exact congruence.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have shift_zero : shift+w ≡ 0 [MOD D.factorial] := by
    rw [shift_sum]
    exact Nat.modEq_zero_iff_dvd.mpr (Nat.factorial_dvd_factorial dr)
  have same : shift ≡ z [MOD D.factorial] :=
    Nat.ModEq.add_right_cancel' w (shift_zero.trans z_zero.symm)
  have shift_dv : C.factorial∣shift := by
    have reduced := Nat.ModEq.of_dvd (Nat.factorial_dvd_factorial cd) same
    exact Nat.modEq_zero_iff_dvd.mp (reduced.trans (Nat.modEq_zero_iff_dvd.mpr dv))
  obtain ⟨U,small,cover⟩ := agr_smooth (D:=R) cpos xx
  have spare_card : (U∪T).card≤x/t := by
    have bound : 2*(t*U.card)≤x := calc
      _ = 2*t*U.card := by ring
      _ ≤ 2*t*(R.factorial*C*2^t) := Nat.mul_le_mul_left _ small
      _ = 2*t*R.factorial*C*2^t := by ring
      _ ≤ x := smooth
    rw [mul_assoc 8 t T.card] at thin
    have total := Nat.mul_le_mul_left t (card_union_le U T)
    rw [mul_add] at total
    apply (Nat.le_div_iff_mul_le tpos).mpr
    rw [mul_comm]
    omega
  refine ⟨w,(U∪T)∩Icc w (C*x),wp,wr,inter_subset_right,
    (card_le_card inter_subset_left).trans spare_card,?_⟩
  intro n hn out
  obtain ⟨wn,ntop⟩ := mem_Icc.mp hn
  have positive : n∈Icc 1 (C*x) := mem_Icc.mpr ⟨by omega,ntop⟩
  have outside : n∉U∪T := fun hu => out (mem_inter.mpr ⟨hu,hn⟩)
  have nu : n∉U := fun hu => outside (mem_union_left _ hu)
  have nt : n∉T := fun hT => outside (mem_union_right _ hT)
  have rough : ¬(∀ p : ℕ, p.Prime → p∣n → p≤R) := fun all => nu (cover n positive all)
  have shifted_hit (pr : n∈(Ioc x (C*x)).filter Nat.Prime) :
      ∃ p : ℕ, p.Prime ∧ p≤R ∧ p∣n+shift := by
    obtain ⟨p,pp,pd,phit⟩ := hit n pr nt
    have reduced := Nat.ModEq.of_dvd (pp.dvd_factorial.mpr pd) same
    exact ⟨p,pp,pd.trans dr,Nat.modEq_zero_iff_dvd.mp
      ((reduced.add_left n).trans (Nat.modEq_zero_iff_dvd.mpr phit))⟩
  obtain ⟨p,pp,px,phit⟩ := agr_offset (cd.trans dr) rx shift_dv positive rough shifted_hit
  by_cases pr : p≤R
  · have divides : p∣n+shift := by simpa [agrResidue,pr] using phit
    have fac : p∣shift+w := by
      rw [shift_sum]
      exact pp.dvd_factorial.mpr pr
    have diff := Nat.dvd_sub divides fac
    rw [show n+shift-(shift+w)=n-w by omega] at diff
    exact Or.inl ⟨p,pp,pr,diff⟩
  · exact Or.inr ⟨p,pp,lt_of_not_ge pr,px,by simpa [agrResidue,pr] using phit⟩

#print axioms ags_spares

end FiveSeedForest
