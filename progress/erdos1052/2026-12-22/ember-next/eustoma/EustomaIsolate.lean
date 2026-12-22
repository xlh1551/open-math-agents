import EustomaRemainder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem eust_isolate (H : EustData e d f x j h u t m q)
    (sq : q=2^u+T^2) (depth : v+1≤u) (small : 2*L<2^(v+1+(v+1)))
    (div : 2^(v+1)∣L) (hit : T^2 ≡ L+1 [MOD 2^(v+1+(v+1))]) : 3∣L := by
  have base : 1 ≡ T^2 [MOD 2^(v+1)] := by
    have one : L+1 ≡ 1 [MOD 2^(v+1)] := Nat.add_modEq_right_iff.mpr div
    exact one.symm.trans (hit.symm.of_dvd (pow_dvd_pow 2 (by omega)))
  have tp : 1≤T^2 := by
    have even : 2∣2^u := pow_dvd_pow 2 (by omega : 1≤u)
    have := H.high.oq
    omega
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' tp).mp base
  have ts : T^2=1+2^(v+1)*z := by omega
  have shape : q=2^(j-x)+(1+2^(v+1)*z) := by rw [sq,H.hu,ts]
  have room := H.wide
  have hu := H.hu
  have root := lantana_root H.high shape (by omega) (by omega) (by omega)
  rw [←ts] at root
  apply spirea_isolate H.legal _ small
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel H.high.big.le]
  exact root.trans hit

theorem eust_clash {K : ℕ} (tr : T%3=0) (adj : T+1=K ∨ K+1=T)
    (eq : L+1+K^2=2^(2*v)+T^2) (div : 3∣L) : False := by
  have ev := bell_even (show 2*v%2=0 by omega)
  have lm := Nat.mod_eq_zero_of_dvd div
  have cmp := congrArg (· % 3) eq
  rw [Nat.add_mod,Nat.add_mod L,lm,Nat.pow_mod K,Nat.add_mod (2^(2*v)),ev,
    Nat.pow_mod T,tr] at cmp
  have km : K%3=1 ∨ K%3=2 := by omega
  rcases km with km|km <;> rw [km] at cmp <;> norm_num at cmp

theorem eust_low {K : ℕ} (H : EustData e d f x j h u t (2*k) q)
    (sq : q=2^u+T^2) (low : k≤u) (tr : T%3=0)
    (adj : T+1=2^t*K ∨ 2^t*K+1=T) : False := by
  obtain ⟨v,W,tv,dep,ow,id,cap⟩ := eust_low_factor H sq low tr adj
  have time := H.time
  obtain ⟨L,small,dv,eq,hit⟩ := eust_remainder (by omega : 1≤v) ow id cap adj
  exact eust_clash tr adj eq (eust_isolate H sq dep small dv hit)

#print axioms eust_isolate
#print axioms eust_clash
#print axioms eust_low

end FiveSeedForest
