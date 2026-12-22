import ImpatiensHeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jon_plus (H : EustData e d f x j h u t m q)
    (lt : v<t) (big : 2≤v) (sq : q=2^u+(2^v+1)^2) : False := by
  have cap : 2*2^v<2^(2*v) := by
    rw [←pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have adj : (2:ℕ)^v+1=2^v+1 := rfl
  obtain ⟨L,sm,dv,eq,_⟩ := eust_remainder (by omega : 1≤v)
    (show Odd (1:ℕ) by decide) (by rw [mul_one] : 2^v=2^v*1) (T:=2^v+1) cap (Or.inr adj)
  rw [←pow_mul (2:ℕ) v,mul_comm v 2] at eq
  have ts : (2^v+1)^2=1+L := by omega
  obtain ⟨z,hz⟩ := dv
  have shape : q=2^(j-x)+(1+2^(v+1)*z) := by rw [sq,H.hu,ts,hz]
  have ht := H.time
  have room := H.wide
  have hu := H.hu
  have root := lantana_root H.high shape (by omega) (by omega) (by omega)
  rw [←hz,←ts] at root
  have one := sycamore_separator H.legal H.high.big.le (by positivity)
    (by rw [ts,Nat.add_sub_cancel_left];exact sm) root
  have cmp := ((show 2^v ≡ 2^(v%4) [MOD 15] from nerine_cycle v).add_right 1).pow 2
  have cut : (2^(v%4)+1)^2 ≡ 1 [MOD 15] := cmp.symm.trans (show (2^v+1)^2 ≡ 1 [MOD 15] from one)
  have := Nat.mod_lt v (by decide : 0<4)
  interval_cases v%4 <;> revert cut <;> decide

theorem jon_nine (H : EustData e d f x j h u t m q) (lt : 1<t)
    (sq : q=2^u+9) : False := by
  have shape : q=2^(j-x)+(1+2^3*1) := by rw [sq,H.hu];rfl
  have ht := H.time
  have room := H.wide
  have hu := H.hu
  have root := lantana_root H.high shape (by decide) (by omega) (by omega)
  have one := sycamore_separator H.legal H.high.big.le (by decide) (by decide) root
  contradiction

#print axioms jon_plus
#print axioms jon_nine

end FiveSeedForest
