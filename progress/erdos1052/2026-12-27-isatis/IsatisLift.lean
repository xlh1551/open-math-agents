import IsatisData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def istNode (q u i A : ℕ) : Bool :=
  let M := 2^i
  (2^u*(A+1)^2+1)%M == ((A+1)*q)%M &&
  (decide (3 < i) || A == 0) && lavDigit M A

def istLift (q u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,i,A => istNode q u i A
  | s+1,i,A => istNode q u i A &&
      [0,1].any fun b => istLift q u s (i+1) (A+2^i*b)

theorem ist_node (H : IstData e d j h u m q) (le : i≤j) :
    istNode q u i ((d-1)%2^i)=true := by
  have big := H.lower.big
  have md := H.lower.main.of_dvd (pow_dvd_pow 2 le)
  have pre := (Nat.mod_modEq (d-1) (2^i)).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  have eq := ((((pre.pow 2).mul_left (2^u)).add_right 1).trans md).trans (pre.mul_right q).symm
  have legal := H.band.legal
  have digit := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases hi : 3 < i
    · exact Or.inl hi
    have eight := H.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  simp only [istNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨eq,base⟩,digit⟩

theorem ist_lift (H : IstData e d j h u m q) (le : i+s≤j) :
    istLift q u s i ((d-1)%2^i)=true := by
  induction s generalizing i with
  | zero =>
    rw [istLift]
    exact ist_node H (by omega)
  | succ s ih =>
    rw [istLift,Bool.and_eq_true]
    obtain ⟨b,hb,eb⟩ := lav_child (d-1) i
    refine ⟨ist_node H (by omega),List.any_eq_true.mpr ⟨b,hb,?_⟩⟩
    rw [←eb]
    exact ih (by omega)

#print axioms ist_node
#print axioms ist_lift

end FiveSeedForest
