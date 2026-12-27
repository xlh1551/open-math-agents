import AnthyllisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q e a : ℕ} {S : Finset ℕ}

-- The TwigResidue and AnthyllisFactor argument works below the full index.
-- For the successor step only q's membership in the full seed is needed.
theorem atr_divisor (D : Data n S) (large : 17≤e) (dv : e∣padicValNat 2 n)
    (qp : Nat.Prime q) (eq : 2^e+1=3*q) (part : a∣e-2) (res : a%6=5) : 5∣a := by
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  have oe := Nat.odd_iff.mp (odd.of_dvd_nat dv)
  have ob : Odd (e-2) := Nat.odd_iff.mpr (by omega)
  have seedQ : q∣2^padicValNat 2 n+1 := by
    apply dvd_trans _ (aty_lift odd dv)
    rw [eq]
    exact dvd_mul_left _ _
  have q2 : q≠2 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) large
    omega
  have qn := to_n qp q2 (seedQ.trans (seed D))
  have id : 3*(q+1)=4*(2^(e-2)+1) := by
    have h : 2^((e-2)+2)+1=3*q := by rwa [Nat.sub_add_cancel (by omega : 2≤e)]
    rw [pow_add] at h
    norm_num1 at h
    omega
  have oa := ob.of_dvd_nat part
  have three : 3∣2^a+1 := by simpa only [one_pow] using oa.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨u,hu⟩ := three
  have child : 3*u∣3*(q+1) := by
    rw [←hu,id]
    exact dvd_mul_of_dvd_right (aty_lift ob part) _
  have uq := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) child
  obtain ⟨r,rp,ru,rr⟩ := exists_prime_mod3 u (aty_mod res hu)
  have hit : r∣2^a+1 := by rw [hu];exact dvd_mul_of_dvd_right ru _
  have r2 : r≠2 := by
    rintro rfl
    have := dvd_pow_self 2 (show a≠0 by omega)
    omega
  have rn := ordinary_successor D qp q2 (fun m => repeated_avoids_seed D m seedQ)
    qn rp r2 (ru.trans uq)
  have rm : r∈S := Classical.byContradiction fun out => bad_residue D rp r2 rr out rn
  have idx := index_order oa hit
  have alt : r=11 ∨ r=17 ∨ r=41 ∨ r=53 := by
    rcases D.shape with h|h <;> rw [h] at rm <;> simp only [mem_insert,mem_singleton] at rm <;> omega
  rcases alt with rfl|rfl|rfl|rfl
  · rwa [order_11] at idx
  all_goals first | rw [order_17] at idx | rw [order_41] at idx | rw [order_53] at idx
  all_goals omega

theorem atr_transfer (D : Data n S) (large : 17≤e) (dv : e∣padicValNat 2 n)
    (qp : Nat.Prime q) (eq : 2^e+1=3*q) (p : ℕ) (pp : p.Prime) (big : 8192≤p)
    (small : p<e) : ¬p∣e ∧ (p%3=2 → ¬e ≡ 2 [MOD p]) := by
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by have := D.residue;omega)
  have prime := aty_prime (odd.of_dvd_nat dv) large qp eq
  constructor
  · intro h
    exact small.ne ((Nat.prime_dvd_prime_iff_eq pp prime).mp h)
  intro res bad
  have part := (Nat.modEq_iff_dvd' (by omega : 2≤e)).mp bad.symm
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have cut := atr_divisor D large dv qp eq part (by omega)
  have eq5 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp cut
  omega

#print axioms atr_divisor
#print axioms atr_transfer

end FiveSeedForest
