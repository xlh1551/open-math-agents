import TradescantiaStart

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def trdDigit (M v : ℕ) : Bool :=
  (v%15 == 3) || ((v+M*1)%15 == 3) || ((v+M*3)%15 == 3) || ((v+M*7)%15 == 3)

theorem trd_digit (zero : z%15=3)
    (digit : z/M%15=0 ∨ z/M%15=1 ∨ z/M%15=3 ∨ z/M%15=7) :
    trdDigit M (z%M)=true := by
  have eq := ((Nat.mod_modEq (z/M) 15).mul_left M).add_left (z%M)
  rw [Nat.mod_add_div] at eq
  unfold Nat.ModEq at eq
  rw [zero] at eq
  simp only [trdDigit,Bool.or_eq_true,beq_iff_eq]
  rcases digit with h|h|h|h <;> rw [h] at eq
  · rw [mul_zero,add_zero] at eq
    exact Or.inl (Or.inl (Or.inl eq))
  · exact Or.inl (Or.inl (Or.inr eq))
  · exact Or.inl (Or.inr eq)
  exact Or.inr eq

theorem trd_mod (H : EndiveRecord e d j h u g m t f x q)
    (tp : 25≤t) (low : (q-1)/2^u=2^(t-3)) (le : i≤t-3) :
    (((d-1)%2^i+1)*(((d-1)/2^u)%2^i)+1)%2^i=0 := by
  have ux := H.ux
  have off := H.offset
  have sc := H.scale
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have high := H.main.high
  have big := H.main.big
  have xp : x+1=t-2+2*h := by omega
  have dv : 2^i∣(d-1)/2^u+f := by
    rw [cms_shift H,low]
    exact dvd_add (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 2 le)
  have total := dvd_mul_of_dvd_right dv d
  rw [mul_add,H.main.df,add_left_comm] at total
  have hit : 2^i∣d*((d-1)/2^u)+1 :=
    (Nat.dvd_add_iff_right (pow_dvd_pow 2 (show i≤e by omega))).mpr total
  have pre := (Nat.mod_modEq (d-1) (2^i)).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  exact ((pre.mul (Nat.mod_modEq ((d-1)/2^u) (2^i))).add_right 1).trans hit.modEq_zero_nat

def trdNode (i A B : ℕ) : Bool :=
  let M := 2^i
  (((A+1)*B+1)%M == 0) && (decide (3 < i) || A == 0) &&
  lavDigit M A && trdDigit M B

theorem trd_node (H : EndiveRecord e d j h u g m t f x q)
    (tp : 25≤t) (low : (q-1)/2^u=2^(t-3)) (res : ((d-1)/2^u)%15=3)
    (le : i≤t-3) : trdNode i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true := by
  have legal := H.band.legal
  have digit := nerine_prefix legal (u+i)
  rw [pow_add,←Nat.div_div_eq_div_mul] at digit
  have dv := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have dy := trd_digit (M:=2^i) res digit
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases hi : 3 < i
    · exact Or.inl hi
    have eight := H.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  simp only [trdNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨trd_mod H tp low le,base⟩,dv⟩,dy⟩

#print axioms trd_digit
#print axioms trd_mod
#print axioms trd_node

end FiveSeedForest
