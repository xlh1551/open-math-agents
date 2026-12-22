import GalanthusCancel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {α β γ : ℤ}

theorem gal_word (ix : Ivy x) (h : GalVal k (x+1)) : k%4=0 := by
  apply aconite_ones ix
  apply (gal_nat (x+1) _).mp
  push_cast
  exact h

theorem gal_run (iy : Ivy Y) (ev : Y/2^L%2=0) (h : GalVal k ((↑(Y/2^L) : ℤ)+2)) :
    k%4=1 := by
  have md : Y/2^L+2 ≡ 2^k [MOD 2^(k+1)] := by
    apply (gal_nat _ _).mp
    push_cast
    exact h
  have pos : 1≤k := by
    by_contra! sm
    rw [show k=0 by omega,Nat.ModEq] at md
    norm_num at md
    omega
  have := delphinium_run iy pos md
  omega

theorem gal_conflict (ix : Ivy x) (iy : Ivy Y) (ev : Y/2^L%2=0)
    (h : GalVal k (((x:ℤ)+1)-((↑(Y/2^L) : ℤ)+2))) :
    k%4=0 ∨ k%4=1 := by
  obtain ⟨a,ha⟩ := gal_exists (by positivity : (x:ℤ)+1≠0)
  obtain ⟨b,hb⟩ := gal_exists (by positivity : (↑(Y/2^L) : ℤ)+2≠0)
  have := gal_word ix ha
  have := gal_run iy ev hb
  have eq := gal_unique h (gal_sub ha hb (by omega))
  omega

#print axioms gal_word
#print axioms gal_run
#print axioms gal_conflict

end FiveSeedForest
