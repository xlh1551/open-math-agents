import UmbellulariaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def vscDigit (r M v : ℕ) : Bool :=
  (v%15 == (r+6)%15) || ((v+M*1)%15 == (r+6)%15) ||
  ((v+M*3)%15 == (r+6)%15) || ((v+M*7)%15 == (r+6)%15)

theorem vsc_digit (res : z%15=(r+6)%15)
    (digit : z/M%15=0 ∨ z/M%15=1 ∨ z/M%15=3 ∨ z/M%15=7) :
    vscDigit r M (z%M)=true := by
  have eq := ((Nat.mod_modEq (z/M) 15).mul_left M).add_left (z%M)
  rw [Nat.mod_add_div] at eq
  unfold Nat.ModEq at eq
  rw [res] at eq
  simp only [vscDigit,Bool.or_eq_true,beq_iff_eq]
  rcases digit with h|h|h|h <;> rw [h] at eq
  · rw [mul_zero,add_zero] at eq
    exact Or.inl (Or.inl (Or.inl eq))
  · exact Or.inl (Or.inl (Or.inr eq))
  · exact Or.inl (Or.inr eq)
  exact Or.inr eq

theorem vsc_mod (H : EndiveRecord e d j h u g m t f x q)
    (tp : 25≤t) (low : jsnBottom q m t=2^(t-2)+r) (le : i≤t-2) :
    (((d-1)%2^i+1)*(pavY d m t%2^i)+2)%2^i=(((d-1)%2^i+1)*r)%2^i := by
  have ux := H.ux
  have off := H.offset
  have sc := H.scale
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have high := H.main.high
  have big := H.main.big
  have ou := H.ou
  have xp : x+1=t-2+2*h := by omega
  have shift := nerine_shift H.main (show j-x=m-t+1 by omega)
  rw [pow_one] at shift
  change pavY d m t+2*f=2*2^(x+1)+jsnBottom q m t at shift
  have sh : pavY d m t+2*f ≡ r [MOD 2^i] := by
    rw [shift,low,←add_assoc]
    exact Nat.add_modEq_right_iff.mpr (dvd_add
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 (show i≤x+1 by omega)) _) (pow_dvd_pow 2 le))
  have md := sh.mul_left d
  rw [mul_add,mul_left_comm d 2,H.main.df,mul_add 2 (2^e),mul_one,add_left_comm] at md
  have drop : 2^i∣2*2^e := dvd_mul_of_dvd_right (pow_dvd_pow 2 (show i≤e by omega)) _
  have aux := drop.zero_modEq_nat.add_right (d*pavY d m t+2)
  rw [zero_add] at aux
  have pre := (Nat.mod_modEq (d-1) (2^i)).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  exact ((pre.mul (Nat.mod_modEq (pavY d m t) (2^i))).add_right 2).trans
    ((aux.trans md).trans (pre.symm.mul_right r))

def vscNode (r i A B : ℕ) : Bool :=
  let M := 2^i
  (((A+1)*B+2)%M == ((A+1)*r)%M) && (decide (3 < i) || A == 0) &&
  lavDigit M A && vscDigit r M B

theorem vsc_node (H : EndiveRecord e d j h u g m t f x q)
    (tp : 25≤t) (low : jsnBottom q m t=2^(t-2)+r) (res : pavY d m t%15=(r+6)%15)
    (le : i≤t-2) : vscNode r i ((d-1)%2^i) (pavY d m t%2^i)=true := by
  have legal := H.band.legal
  have digit := nerine_prefix legal (m-t+i)
  rw [pow_add,←Nat.div_div_eq_div_mul] at digit
  have dv := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have dy := vsc_digit (M:=2^i) res digit
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases hi : 3 < i
    · exact Or.inl hi
    have eight := H.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  simp only [vscNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨vsc_mod H tp low le,base⟩,dv⟩,dy⟩

#print axioms vsc_digit
#print axioms vsc_mod
#print axioms vsc_node

end FiveSeedForest
