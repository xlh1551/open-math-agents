import LavateraAvoid

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def lavNode (t E i A B : ℕ) : Bool :=
  let M := 2^i
  let N := 2^(t-3)
  let C := (M-1-A)*(9*N)+(2^E+1)
  ((A+1)*(M+N-B)%M == 1%M) && (decide (3 < i) || A == 0) &&
  lavDigit M A && lavDigit M B &&
  ((M-B)%11 != 0) && ((M-B)%13 != 0) && (C%11 != 0) && (C%13 != 0)

theorem lav_node (H : DorRun e d u g m t f x q a) (le : i≤27) :
    lavNode t (e%60) i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true := by
  have legal := H.main.band.legal
  have digit := nerine_prefix legal (u+i)
  rw [pow_add,←Nat.div_div_eq_div_mul] at digit
  have dv := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have dy := lav_digit (M:=2^i) H.residue digit
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases hi : 3 < i
    · exact Or.inl hi
    have eight := H.main.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  obtain ⟨y11,x11⟩ := lav_avoid (p:=11) H (by decide) (by decide) (by decide)
    (by decide) (by decide) i
  obtain ⟨y13,x13⟩ := lav_avoid (p:=13) H (by decide) (by decide) (by decide)
    (by decide) (by decide) i
  simp only [lavNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne,ne_eq]
  simp only [Nat.dvd_iff_mod_eq_zero] at y11 y13 x11 x13
  exact ⟨⟨⟨⟨⟨⟨⟨lav_mod H le,base⟩,dv⟩,dy⟩,y11⟩,y13⟩,x11⟩,x13⟩

def lavWalk (t E : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,A,B => !lavNode t E i A B
  | s+1,i,A,B => !lavNode t E i A B || [0,1].all fun b => [0,1].all fun c =>
      lavWalk t E s (i+1) (A+2^i*b) (B+2^i*c)

theorem lav_reach (H : DorRun e d u g m t f x q a) (le : i+s≤27)
    (ok : lavWalk t (e%60) s i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true) : False := by
  induction s generalizing i with
  | zero =>
    rw [lavWalk,lav_node H (by omega)] at ok
    contradiction
  | succ s ih =>
    rw [lavWalk,lav_node H (by omega)] at ok
    simp only [Bool.not_true,Bool.false_or,List.all_eq_true] at ok
    obtain ⟨b,hb,eb⟩ := lav_child (d-1) i
    obtain ⟨c,hc,ec⟩ := lav_child ((d-1)/2^u) i
    apply ih (i:=i+1) (by omega)
    rw [eb,ec]
    exact ok b hb c hc

#print axioms lav_node
#print axioms lav_reach

end FiveSeedForest
