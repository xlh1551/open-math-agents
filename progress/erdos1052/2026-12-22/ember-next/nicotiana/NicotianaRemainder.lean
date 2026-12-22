import NicotianaQuarter

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nicotiana_phase (en : n%2=0) (np : 6≤n) :
    2^(n-1)%15=2 ∨ 2^(n-1)%15=8 := by
  rw [nerine_cycle]
  rcases (by omega : (n-1)%4=1 ∨ (n-1)%4=3) with eq|eq <;> rw [eq] <;> decide

theorem nicotiana_positive (H : Mallow x z T n) : 2^(n-1)<T+x := by
  have np := H.np
  have sum := H.sum
  have rp := H.right
  have xp := H.xp
  have pow : 2^n=2*2^(n-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have low : 2^(n-1)≤T+x+1 := by
    by_contra! no
    have neg := Nat.mul_le_mul_left (2^n) (by omega : 2*T+2*x+4≤2^n)
    have id := congrArg (fun m : ℕ => m^2) sum
    have cross := congrArg (fun m : ℕ => m*x) sum
    nlinarith only [rp,id,cross,neg,Nat.zero_le (x^2),show 0<2^n by positivity]
  have ox := H.ox
  have xm := H.xm
  have phase := nicotiana_phase H.en np
  have ht := H.ht.valid 0 (by omega)
  have ev := H.ht.even 0 (by omega)
  simp only [pow_zero,Nat.div_one] at ht ev
  have := dvd_pow_self 2 (show n-1≠0 by omega)
  omega

theorem nicotiana_remainder (H : Mallow x z T n) :
    ∃ F, 0<F ∧ T+x=2^(n-1)+F ∧
      4*2^n*F<2*x^2 ∧ 2*x^2<4*2^n*F+5*2^n := by
  have pos := nicotiana_positive H
  let F := T+x-2^(n-1)
  have eq : T+x=2^(n-1)+F := by unfold F;omega
  have pow : 2^n=2*2^(n-1) := by rw [←pow_succ',Nat.sub_add_cancel (by have := H.np;omega)]
  have val : 2*T+2*x=2^n+2*F := by omega
  have sum := H.sum
  have id := congrArg (fun m : ℕ => m^2) sum
  have cross := congrArg (fun m : ℕ => m*x) sum
  have times := congrArg (fun m : ℕ => m*2^n) val
  refine ⟨F,by omega,eq,?_,?_⟩
  · nlinarith only [id,cross,times,H.left]
  nlinarith only [id,cross,times,H.right]

#print axioms nicotiana_phase
#print axioms nicotiana_positive
#print axioms nicotiana_remainder

end FiveSeedForest
