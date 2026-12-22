import ZelkovaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure ZelkPoint (E D A w s r b u i k : ℕ) : Prop where
  bound : i < 2^w
  data : ∃ d q, ZelkRow (E+D*i) d s r q k b A ∧ (d-1)%2^(w+A+4)=u

theorem zelk_line (step : YlangStep D a) (room : a ≤ A)
    (one : ZelkPoint E D A w s r b u i x) (two : ZelkPoint E D A w s r b u j y)
    (three : ZelkPoint E D A w s r b u l z) :
    zelkDet i j l x y z = 0 := by
  obtain ⟨d,p,R₀,u₀⟩ := one.data
  obtain ⟨f,q,R₁,u₁⟩ := two.data
  obtain ⟨g,t,R₂,u₂⟩ := three.data
  have ep : E+D*i ≠ 0 := by have := Nat.odd_iff.mp R₀.odd; omega
  have low : 2^s ≤ E+D*i := by rw [R₀.scale]; exact Nat.pow_log_le_self 2 ep
  apply zelk_zero low (zelk_power step (by omega : a ≤ w+A+4) R₀.odd
    (zelk_transfer R₀ R₁ (u₀.trans u₁.symm)) (zelk_transfer R₀ R₂ (u₀.trans u₂.symm)))
  rw [zelk_identity (Nat.add_right_cancel (R₀.eq.trans R₁.eq.symm))
    (Nat.add_right_cancel (R₀.eq.trans R₂.eq.symm))]
  have left := zelk_side R₀.small R₁.small R₀.short one.bound three.bound R₂.size
  have right := zelk_side R₀.small R₂.small R₀.short one.bound two.bound R₁.size
  rw [←abs_neg] at right
  have mid := crocus_sum left right
  rw [←sub_eq_add_neg,max_self] at mid
  exact mid

theorem zelk_unique (step : YlangStep D a) (room : a ≤ A)
    (one : ZelkPoint E D A w s r b u i x) (two : ZelkPoint E D A w s r b u j x) :
    i=j := by
  obtain ⟨d,p,R₀,u₀⟩ := one.data
  obtain ⟨f,q,R₁,u₁⟩ := two.data
  have hit := zelk_transfer R₀ R₁ (u₀.trans u₁.symm)
  exact (ylang_cancel step R₀.mod4
    (hit.of_dvd (pow_dvd_pow 2 (by omega : a+1+w ≤ w+A+4)))).eq_of_lt_of_lt one.bound two.bound

#print axioms zelk_line
#print axioms zelk_unique

end FiveSeedForest
