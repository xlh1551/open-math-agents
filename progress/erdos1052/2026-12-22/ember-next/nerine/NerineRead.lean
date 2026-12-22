import NerineHigh

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nerine_read (H : NettleUpper e d f x j h q)
    (legal : Ivy (d-1)) (ee : e%8=1)
    (split : j-x=i+c) (z : ℕ) (mod : 2^(x+1)%15=z) :
    let n := (q-1)/2^i
    let y := (d-1)/2^i
    (y+2^c*3)%15=(2^c*z+n)%15 ∧
      (y%15=0 ∨ y%15=1 ∨ y%15=3 ∨ y%15=7) := by
  intro n y
  have a := (show f ≡ 3 [MOD 15] from nerine_cofactor H legal ee).mul_left (2^c)
  have b := (show 2^(x+1) ≡ z [MOD 15] by
    change 2^(x+1)%15=z%15
    rw [←mod,Nat.mod_mod]).mul_left (2^c)
  have sh := nerine_shift H split
  have start := a.symm.add_left y
  unfold y at start
  rw [sh] at start
  exact ⟨start.trans (b.add_right _),nerine_prefix legal i⟩

theorem nerine_first (H : NettleUpper e d f x j h q)
    (legal : Ivy (d-1)) (ee : e%8=1)
    (mod : (x+1)%4=0 ∨ (x+1)%4=1) (le : q≤2^(j-x)) : False := by
  have h := nerine_read H legal ee (i:=j-x) (c:=0) rfl _ (nerine_cycle (x+1))
  dsimp only at h
  rw [Nat.div_eq_of_lt (show q-1<2^(j-x) by have := H.oq;omega)] at h
  rcases mod with m|m <;> rw [m] at h <;> omega

#print axioms nerine_read
#print axioms nerine_first

end FiveSeedForest
