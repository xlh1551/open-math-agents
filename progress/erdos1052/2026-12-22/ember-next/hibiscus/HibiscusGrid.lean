import HibiscusLimit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- Odd offsets 2i+1 in a block of length 2^s starting at i=b. -/
def hibiscusBlock (a u : ℕ) : ℕ → ℕ → Bool
  | 0, b => decide ((2^(2*a+u)+1)%(2^a+(2*b+1))≠0)
  | s+1, b => hibiscusBlock a u s b && hibiscusBlock a u s (b+2^s)

theorem hibiscus_block (ok : hibiscusBlock a u s b=true)
    (low : b ≤ i) (lt : i<b+2^s) : ¬(2^a+(2*i+1))∣2^(2*a+u)+1 := by
  induction s generalizing b with
  | zero =>
    rw [pow_zero] at lt
    rw [show i=b by omega]
    rw [hibiscusBlock,decide_eq_true_eq] at ok
    exact fun dv => ok (Nat.mod_eq_zero_of_dvd dv)
  | succ s ih =>
    rw [hibiscusBlock,Bool.and_eq_true] at ok
    rw [pow_succ] at lt
    by_cases cut : i<b+2^s
    · exact ih ok.1 low cut
    exact ih ok.2 (by omega) (by omega)

def hibiscusH (a u : ℕ) := a+1-(a*(4*a-u))/(2*(4*a+u))

abbrev HibiscusCheck (a u h : ℕ) :=
  let g := 2*a+u+4-4*h
  let v := 4*a+u
  let r := u-a
  let T := a+2-h
  2≤a ∧ 3≤h ∧ h≤a+1 ∧ h%2=1 ∧ u%2=1 ∧ 3≤g ∧
  2*h+2≤a+u ∧ 3*h≤a+u+4 ∧ (5≤h → 3*h≤a+u+3) ∧
  v*g≤u^2 ∧ u^2<v*(g+2) ∧
  (a<u → u<2*a → a≤4*T) ∧
  (2*a<u → u≤3*a → a<5*T) ∧
  (3*a<u → a≤6*T) ∧
  (a<u → 2*r≤a → 4*a≤2*r+13*T+1 ∧
    (min r (a-2*r)+4*a<2*r+13*T+1 ∨ min r (a-2*r)+a<4*T+3))

def hibiscusRow (a u : ℕ) : Bool :=
  let h := hibiscusH a u
  if u%2=1 then
    if h%2=1 then
      if u^2<(4*a+u)*(2*a+u+4-4*h+2) then
        if 3*h≤a+u+4 then
          if a≤44 ∨ a≤4*(a+2-h) then
            if HibiscusCheck a u h then hibiscusBlock a u (a+1-h) 0 else true
          else true
        else true
      else true
    else true
  else true

def hibiscusGap (a i : ℕ) := if a≤44 then 2*i+1 else a+i+1
def hibiscusLen (a : ℕ) := if a≤44 then 2*a else a/2

def hibiscusLine (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => hibiscusLine a i && hibiscusRow a (hibiscusGap a i)

def hibiscusGrid (b : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => hibiscusGrid b i && hibiscusLine (b+i+1) (hibiscusLen (b+i+1))

theorem hibiscus_line (ok : hibiscusGrid b n=true) (ap : b<a) (an : a≤b+n) :
    hibiscusLine a (hibiscusLen a)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hibiscusGrid,Bool.and_eq_true] at ok
    rcases (show a≤b+n ∨ a=b+n+1 by omega) with h|rfl
    · exact ih ok.1 h
    exact ok.2

#print axioms hibiscus_block
#print axioms hibiscus_line

end FiveSeedForest
