import YellowwoodDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure ZelkRow (e d s r q k z A : ℕ) extends YlangRow e d s r q k z where
  short : r ≤ A
  near : q < 2^(s+r)
  small : q < 2^(s+A-r)

theorem zelk_transfer (one : ZelkRow e d s r q k z A) (two : ZelkRow f x s r p l z A)
    (low : (d-1)%2^t=(x-1)%2^t) : e*k ≡ f*l [MOD 2^t] := by
  by_cases le : t ≤ s+r
  · exact (ylang_transfer one.toYlangRow two.toYlangRow le).mp low
  have hit := (ylang_transfer one.toYlangRow two.toYlangRow (t:=s+r) le_rfl).mp
    (Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : s+r ≤ t)) low)
  have same : q+e*k=p+f*l := Nat.add_right_cancel (one.eq.trans two.eq.symm)
  have add : q+e*k ≡ p+f*l [MOD 2^(s+r)] := by rw [same]
  have fixed := (Nat.ModEq.add_right_cancel hit add).eq_of_lt_of_lt one.near two.near
  rw [fixed] at same
  rw [Nat.add_left_cancel same]

theorem zelk_diff (step : YlangStep D a) (room : a ≤ t) (odd : Odd (E+D*i))
    (hit : (E+D*i)*k ≡ (E+D*j)*l [MOD 2^t]) : k ≡ l [MOD 2^a] := by
  have eq := (hit.of_dvd (pow_dvd_pow 2 room)).trans ((ylang_step_low step E i j).mul_right l).symm
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right a).symm eq

theorem zelk_strip {δ : ℤ} (step : YlangStep D a)
    (hit : (2:ℤ)^(a+t) ∣ D*δ) : (2:ℤ)^t ∣ δ := by
  obtain ⟨o,odd,rfl⟩ := step
  have nat := Int.natAbs_dvd_natAbs.mpr hit
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide,
    pow_add,mul_assoc] at nat
  have cop := ((Nat.coprime_two_right.mpr odd).pow_right t).symm
  have take := cop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by positivity) nat)
  apply Int.natAbs_dvd_natAbs.mp
  rwa [Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide]

#print axioms zelk_transfer
#print axioms zelk_diff
#print axioms zelk_strip

end FiveSeedForest
