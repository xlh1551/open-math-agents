import SaffronPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem saffron_sweep (pp : p.Prime) (nob : ¬p∣b) (nof : ¬p∣F)
    (Y M N : ℕ) : ∃ t : ℕ, 1≤t ∧ t≤p ∧ Y+M+b*(F*t) ≡ N [MOD p] := by
  have co : (b*F).Coprime p := (pp.coprime_iff_not_dvd.mpr
    (fun h => (pp.dvd_mul.mp h).elim nob nof)).symm
  let y := Y+M
  obtain ⟨t,lt,rem⟩ := Nat.exists_mul_mod_eq_of_coprime (N+p-y%p) co pp.ne_zero
  have hit : y+b*F*t ≡ N [MOD p] := by
    apply ((Nat.mod_modEq y p).symm.add (show b*F*t ≡ N+p-y%p [MOD p] from rem)).trans
    rw [Nat.add_sub_of_le (show y%p≤N+p by have := Nat.mod_lt y pp.pos;omega)]
    exact Nat.add_modEq_left_iff.mpr (dvd_refl p)
  by_cases zero : t=0
  · rw [zero,mul_zero,add_zero] at hit
    exact ⟨p,pp.pos,le_rfl,
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (dvd_mul_left p F) b)).trans hit⟩
  exact ⟨t,by omega,lt.le,by rwa [←mul_assoc]⟩

theorem saffron_collision (pp : p.Prime) (oddp : p≠2) (odd : Odd R)
    (base : R*F+1=2^l) (dv : p∣R) (nof : ¬p∣F) (nob : ¬p∣b)
    (small : b<R) (wl : M<F) (wr : N<F) (size : l*p≤n)
    (md : R*(Y+M) ≡ R*N+b [MOD 2^n]) :
    ∃ j : ℕ, j≤n ∧ p∣Y/2^j+1 := by
  obtain ⟨t,pos,low,hit⟩ := saffron_sweep pp nob nof Y M N
  obtain ⟨T,link,rem,high⟩ := saffron_period base dv t
  have cut := (Nat.mul_le_mul_left l low).trans size
  have bp : 0<b := by by_contra! h;apply nob;rw [show b=0 by omega];exact dvd_zero _
  have ft := (Nat.le_mul_of_pos_right F pos).trans high
  have eq := saffron_block link bp small (wl.trans_le ft) (wr.trans_le ft) odd
    (md.of_dvd (pow_dvd_pow 2 cut))
  have step := ((rem.mul_left b).add_left (Y+M)).trans hit
  rw [eq] at step
  rcases pp.dvd_mul.mp (Nat.add_modEq_right_iff.mp step) with power|yes
  · exact (oddp ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow power))).elim
  exact ⟨_,cut,yes⟩

#print axioms saffron_sweep
#print axioms saffron_collision

end FiveSeedForest
