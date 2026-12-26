import UmbellulariaShort

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem umb_walk (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (er : e%4=3) (hl : l=bayHeight d%60) (em : E=e%60)
    (div : 143∣d-1) (bound : 2*t-4≤m) (start : t-1≤k) (deep : k≤m) (r : ℕ) :
    umbShort l E t r k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  induction r generalizing k with
  | zero =>
    rw [umbShort]
    exact umb_node bad H tp er hl em div start deep
  | succ r ih =>
    rw [umbShort,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨umb_node bad H tp er hl em div start deep,?_⟩
    by_cases ke : k=m
    · subst k
      left
      rw [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨bound,yus_end H hl er.symm⟩
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) (show k+1≤m by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩)
    have step := ih (k:=k+1) (by omega) (by omega)
    unfold jsnTop jsnBottom at *
    rwa [pi,nb] at step

def umbRoot (l E t : ℕ) : Bool :=
  umbShort l E t 124 (t-1) (2^(t-1)+1) (2^(t-3))

theorem umb_root (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 25≤t) (tr : t%4=2) (er : e%4=3)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-2)=2^(t-2))
    (hl : l=bayHeight d%60) (em : E=e%60) : umbRoot l E t=true := by
  obtain ⟨top,lim⟩ := trd_top bad H tp tr head
  have low := (trd_low bad H tp tr er head).1
  have div := (trd_primes bad H tp tr er head).2.1
  have off := H.offset
  have bot : jsnBottom q m (t-1)=2^(t-3) := by
    rwa [jsnBottom,show m-(t-1)=u by omega]
  have path := umb_walk bad H tp er hl em div lim le_rfl (by omega) 124
  rw [top,bot] at path
  exact path

#print axioms umb_walk
#print axioms umb_root

end FiveSeedForest
