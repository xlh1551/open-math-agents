import YellowwoodBand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def yellowK (r : ℕ) : ℕ := (5*r+17)/18

def yellowKey (r k : ℕ) := 2^(yellowK r+3)+k%2^(yellowK r+3)

theorem yellow_key (r k : ℕ) :
    Nat.log 2 (yellowKey r k)=yellowK r+3 ∧ yellowKey r k<2^(yellowK r+4) := by
  have low : 2^(yellowK r+3)≤yellowKey r k := Nat.le_add_right _ _
  have high : yellowKey r k<2^(yellowK r+4) := by
    have := Nat.mod_lt k (by positivity : 0<2^(yellowK r+3))
    unfold yellowKey
    rw [pow_succ 2 (yellowK r+3)];omega
  have pos := lt_of_lt_of_le (by positivity) low
  have up := Nat.log_lt_of_lt_pow pos.ne' high
  exact ⟨Nat.le_antisymm (Nat.le_of_lt_succ up) (Nat.le_log_of_pow_le (by decide) low),high⟩

theorem yellow_recover (eq : yellowKey r k=yellowKey t l) (res : r%4=t%4) :
    r=t := by
  have hit := congrArg (Nat.log 2) eq
  rw [(yellow_key r k).1,(yellow_key t l).1] at hit
  unfold yellowK at hit
  omega

theorem yellow_params (short : r≤2*w) :
    yellowK r≤yellowK (2*w) ∧ yellowK (2*w)≤w ∧
    r+yellowK (2*w)≤2*w+yellowK r ∧
    r+2*yellowK (2*w)≤2*w+2*yellowK r+1 := by
  unfold yellowK
  omega

#print axioms yellow_key
#print axioms yellow_recover
#print axioms yellow_params

end FiveSeedForest
