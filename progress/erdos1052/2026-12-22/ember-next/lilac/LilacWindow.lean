import KunzeaSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Lilac (x n : ℕ) : Prop where
  valid : ∀ i, i<n → x/2^i%15=0 ∨ x/2^i%15=1 ∨ x/2^i%15=3 ∨ x/2^i%15=7
  even : ∀ i, i<n → x/2^i%2=0 → x/2^i%15=0
  crop : ∀ i, i+4≤n → x/2^i%240∈oxalList

theorem lilac_shift (sum : z/2^t=C+x) (high : 15*2^n∣C) (le : i+k≤n) :
    z/2^(t+i) ≡ x/2^i [MOD 15*2^k] := by
  have dvd : 2^i*(15*2^k)∣C := by
    rw [mul_left_comm,←pow_add]
    exact (Nat.mul_dvd_mul_left 15 (pow_dvd_pow 2 le)).trans high
  obtain ⟨a,eq⟩ := dvd
  rw [pow_add,←Nat.div_div_eq_div_mul,sum,eq,mul_assoc,add_comm,
    Nat.add_mul_div_left _ _ (by positivity)]
  simpa only [add_zero] using (dvd_mul_right (15*2^k) a).modEq_zero_nat.add_left (x/2^i)

theorem lilac_window (legal : Ivy z) (sum : z/2^t=C+x) (high : 15*2^n∣C) :
    Lilac x n := by
  constructor
  · intro i lt
    have md := lilac_shift sum high (by omega : i+1≤n)
    have hp := nerine_prefix legal (t+i)
    change z/2^(t+i)%30=x/2^i%30 at md
    omega
  · intro i lt ev
    have md := lilac_shift sum high (by omega : i+1≤n)
    change z/2^(t+i)%30=x/2^i%30 at md
    have hp := waterlily_even (i:=t+i) legal rfl (by omega)
    omega
  · intro i le
    have md := lilac_shift sum high le
    change z/2^(t+i)%240=x/2^i%240 at md
    rw [←md]
    exact oxal_window legal _

theorem lilac_top : ∀ a∈oxalList, 8≤a → a≤15 → a=15 := by decide +kernel

theorem lilac_forbid : ∀ a∈oxalList, a%8≠2 := by decide +kernel

theorem lilac_pair : ∀ a∈oxalList, ∀ b∈oxalList,
    (a+b)%240<71 ∨ 74<(a+b)%240 := by decide +kernel

#print axioms lilac_shift
#print axioms lilac_window
#print axioms lilac_top
#print axioms lilac_forbid
#print axioms lilac_pair

end FiveSeedForest
