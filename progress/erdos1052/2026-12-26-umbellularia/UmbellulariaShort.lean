import UmbellulariaFilters

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def umbNode (l E t k p n : ℕ) : Bool :=
  let i := k+1-t
  xanNode l 3 t k p n &&
    ([61,151].all fun r => !(p%r == 2^(l+k)%r)) &&
    ([11,13].all fun r => !((2^i*2^(t-2+2*l)+n+1)%r == (2^i*(2^E+1))%r))

def umbShort (l E t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,p,n => umbNode l E t k p n
  | r+1,k,p,n =>
    umbNode l E t k p n && ((decide (2*t-4≤k) && xanEnd l 3 t k n) ||
      [0,1].any fun b => [0,1].any fun c => umbShort l E t r (k+1) (2*p+b) (2*n+c))

theorem umb_node (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (er : e%4=3) (hl : l=bayHeight d%60) (em : E=e%60)
    (div : 143∣d-1) (start : t-1≤k) (deep : k≤m) :
    umbNode l E t k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  have large := H.large
  simp only [umbNode,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne]
  refine ⟨⟨yus_node bad H hl er.symm (by omega) deep,?_⟩,?_⟩
  · intro p hp
    have facts : p.Prime ∧ p≠2 ∧ p≤151 ∧ 2^60 ≡ 1 [MOD p] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> decide
    exact umb_high bad H hl deep facts.1 facts.2.1 (by have := facts.2.2.1; omega) facts.2.2.2
  intro p hp
  have facts : p.Prime ∧ p≠2 ∧ p≤13 ∧ p∣143 ∧ 2^60 ≡ 1 [MOD p] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide
  obtain ⟨pr,odd,sz,dv,cy⟩ := facts
  have sh := umb_low_eq H tp hl em deep (show k+1=t+(k+1-t) by omega) (dv.trans div) cy
  intro hit
  have eq := sh.add_right 1
  rw [add_right_comm] at eq
  have kill := (Nat.add_modEq_right_iff.mp (eq.trans (show _ ≡ 2^(k+1-t)*(2^E+1) [MOD p] from hit)))
  exact saffron_avoid bad pr odd (ulmus_small bad (by omega)) _ kill

#print axioms umb_node

end FiveSeedForest
