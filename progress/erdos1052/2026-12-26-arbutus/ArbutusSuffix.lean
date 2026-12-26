import ZenobiaBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem arb_low (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)) :
    (q-1)/2^u=2^(t-3) ∧ ((d-1)/2^u)%15=0 := by
  have off := H.offset
  have ou := H.ou
  have mt : t≤m := by omega
  have suc : t-1+1=t := by omega
  have line := (spn_start bad H head tp (by omega) le_rfl).1
  have eq := pav_sum bad H (show t-1≤m by omega)
  rw [head,pow_succ'] at eq
  have two : 2^(t-1)=2*2^(t-2) := by rw [←pow_succ',show t-2+1=t-1 by omega]
  have four : 2^(t-2)=2*2^(t-3) := by rw [←pow_succ',show t-3+1=t-2 by omega]
  obtain ⟨b,bb,nb,yb⟩ := pav_copy H suc.ge (suc.le.trans mt)
  rw [suc] at nb yb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
  have low : jsnBottom q m (t-1)=2^(t-3) := by omega
  have yp : endiveDigit (pavY d m (t-1)%15)=true := endive_digit H.band.legal _
  have yc : endiveDigit (pavY d m t%15)=true := endive_digit H.band.legal _
  have yz := (pav_double yp yc (by omega)).1
  rw [jsnBottom,show m-(t-1)=u by omega] at low
  rw [pavY,show m-(t-1)=u by omega] at yz
  exact ⟨low,yz⟩

def arbNode (i A B : ℕ) : Bool :=
  let M := 2^i
  (((A+1)*B+1)%M == 0) && (decide (3 < i) || A == 0) &&
  lavDigit M A && lavDigit M B

theorem arb_node (H : EndiveRecord e d j h u g m t f x q)
    (tp : 25≤t) (low : (q-1)/2^u=2^(t-3)) (res : ((d-1)/2^u)%15=0)
    (le : i≤t-3) : arbNode i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true := by
  have legal := H.band.legal
  have digit := nerine_prefix legal (u+i)
  rw [pow_add,←Nat.div_div_eq_div_mul] at digit
  have dv := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have dy := lav_digit (M:=2^i) res digit
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases hi : 3 < i
    · exact Or.inl hi
    have eight := H.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  simp only [arbNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨trd_mod H tp low le,base⟩,dv⟩,dy⟩

def arbPossible (p s A : ℕ) : Bool :=
  (List.range p).any fun v =>
    (List.range (s+1)).all fun i => !((v+2^i)%p == A%2^i%p)

theorem arb_possible (bad : PoppyBad e d) (prime : p.Prime) (oddp : p≠2)
    (small : p≤17) (s : ℕ) :
    arbPossible p s ((d-1)%2^s)=true := by
  obtain ⟨_,_,big,_⟩ := quill_facts bad
  refine List.any_eq_true.mpr ⟨(d-1)%p,List.mem_range.mpr (Nat.mod_lt _ prime.pos),?_⟩
  apply List.all_eq_true.mpr
  intro i hi
  have le : i≤s := Nat.le_of_lt_succ (List.mem_range.mp hi)
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le),Bool.not_eq_true']
  apply beq_eq_false_iff_ne.mpr
  intro eq
  have id := Nat.mod_add_div (d-1) (2^i)
  have md : (d-1)%2^i+2^i*((d-1)/2^i+1) ≡ (d-1)%2^i+0 [MOD p] := by
    rw [Nat.mul_succ,←add_assoc,id,add_zero]
    exact (((Nat.mod_modEq (d-1) p).add_right (2^i)).symm.trans eq)
  have dv := Nat.add_modEq_left_iff.mp md
  exact saffron_avoid bad prime oddp (ulmus_small bad (by omega)) i
    ((prime.dvd_mul.mp dv).resolve_left (lav_nopow prime oddp i))

#print axioms arb_low
#print axioms arb_node
#print axioms arb_possible

end FiveSeedForest
