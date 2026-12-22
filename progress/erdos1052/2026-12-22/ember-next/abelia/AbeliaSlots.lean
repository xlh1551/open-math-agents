import AbeliaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def abSlots (s : ℕ) := Nat.log 2 s/2+1

theorem ab_slots (log : t=Nat.log 2 s) (b : 19≤s) (small : 11+4*A<s)
    (ka : k+1=A) : 7*((k+3)/2)≤4^(abSlots s) := by
  have l : 4≤t := by rw [log];exact Nat.le_log_of_pow_le (by decide) (by omega)
  have next := Nat.lt_pow_succ_log_self (by decide : 1<2) s
  rw [←log] at next
  have up : 2^(t+1)≤4^(abSlots s) := by
    unfold abSlots
    rw [←log,show (4:ℕ)=2^2 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem ab_compare (log : t=Nat.log 2 s) (large : 128≤s) :
    8*(abSlots s+2)≤7*t ∧ 32*(13+t)≤5*s := by
  have l : 7≤t := by rw [log];exact Nat.le_log_of_pow_le (by decide) (by omega)
  have step : ∀ n : ℕ, 7≤n → 32*(13+n)≤5*2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ];omega
  have bound := step t l
  have pow : 2^t≤s := by rw [log];exact Nat.pow_log_le_self 2 (by omega)
  unfold abSlots
  rw [←log]
  omega

theorem ab_lower (gcap : g≤s-12) (large : 128≤s)
    (log : s≤13+Nat.log 2 g+4*A) (sq : A^2≤b*(abSlots s+2)*r) :
    s^2≤20*b*Nat.log 2 s*r := by
  obtain ⟨low,up⟩ := ab_compare rfl large
  have gg := Nat.log_mono_right (b:=2) (by omega : g≤s)
  have frac := Nat.pow_le_pow_left (show 27*s≤128*A by omega) 2
  have m := Nat.mul_le_mul_left (b*r) low
  nlinarith only [frac,m,sq,Nat.zero_le (b*Nat.log 2 s*r)]

#print axioms ab_slots
#print axioms ab_compare
#print axioms ab_lower

end FiveSeedForest
