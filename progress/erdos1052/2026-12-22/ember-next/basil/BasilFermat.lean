import BasilPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def basilParent (h : ℕ) := 2*2^h-3

theorem basil_fermat (low : 4≤h) (pr : (basilParent h).Prime) :
    basilIter (basilParent h) (h+1) = 16 := by
  have l := Nat.pow_le_pow_right (by decide : 0<2) low
  have big : 16<basilParent h := by unfold basilParent;omega
  have co : Nat.Coprime 2 (basilParent h) := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro dvd
    have := Nat.le_of_dvd (by decide : 0<2) dvd
    omega
  have eq : 2^(h+1) = (basilParent h-1)+4 := by
    rw [pow_succ]
    unfold basilParent
    omega
  have md : basilIter (basilParent h) (h+1) ≡ 16 [MOD basilParent h] := by
    apply (basil_iter _ _).trans
    rw [eq,pow_add]
    exact (Nat.ModEq.pow_card_sub_one_eq_one pr co).mul_right (2^4)
  unfold Nat.ModEq at md
  rw [Nat.mod_eq_of_lt (basil_iter_lt (by omega : 2<basilParent h) _),
    Nat.mod_eq_of_lt big] at md
  exact md

def basilReject (h : ℕ) : Bool :=
  decide (basilIter (basilParent h) (h+1)%1000003≠16)

theorem basil_reject (low : 4≤h) (pr : (2*2^h-3).Prime) (test : basilReject h=true) : False := by
  have eq := basil_fermat low pr
  unfold basilReject at test
  rw [eq] at test
  contradiction

#print axioms basil_fermat
#print axioms basil_reject

end FiveSeedForest
