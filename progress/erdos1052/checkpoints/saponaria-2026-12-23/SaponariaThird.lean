import SaponariaCeiling

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem spn_third (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (low : t≤k) (deep : k≤m) :
    pavY d m k%3=(8*2^(k-2)+jsnBottom q m k)%3 := by
  induction k,low using Nat.le_induction with
  | base =>
    have odd : e%6=1 := by
      obtain ⟨n,S,D,_,rfl,_⟩ := bad
      exact D.residue
    have sh := spn_shift H tp
    rcases (show e%4=1 ∨ e%4=3 by omega) with h|h <;> rw [h] at sh <;> omega
  | succ i low ih =>
    have prev := ih (by omega)
    obtain ⟨b,_,nb,yb⟩ := pav_copy H (by omega) deep
    rw [show i+1-2=i-2+1 by omega,pow_succ]
    omega

theorem spn_outer (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (head : jsnTop d (bayWidth d) (bayHeight d) a=2^a)
    (tp : 25≤t) (floor : t/2≤a) (edge : k=2*a+2) (more : k+1≤m)
    (one : jsnBottom q m k+pavC d (k-1)=3*2^(k-2)) : False := by
  have cy := spn_third bad H tp (show t≤k by omega) (by omega)
  have even : 2^(k-2)%3=1 := by have := rll_pow (k-2);omega
  have cd := pav_digit bad H (by omega : 2≤k-1) (by omega)
  have yd : endiveDigit (pavY d m k%15)=true := endive_digit H.band.legal _
  have c3 := pav_mod3 cd
  have y3 := pav_mod3 yd
  have cn : pavC d (k-1)%15≠0 := by omega
  have yn : pavY d m k%15≠0 := by omega
  have suc : k-1+1=k := by omega
  obtain ⟨i,ii,ci⟩ := pav_child bad H (show k-1+1≤m by omega)
  rw [suc] at ci
  obtain ⟨b,bb,nb,yb⟩ := pav_copy H (by omega) more
  have cb : i≠0 := by
    intro z
    exact cn (pav_double cd (pav_digit bad H (by omega) (show k≤m by omega)) (by omega)).1
  have yb' : b≠0 := by
    intro z
    have ny : endiveDigit (pavY d m (k+1)%15)=true := endive_digit H.band.legal _
    exact yn (pav_double yd ny (by omega)).1
  have ceil := spn_cap bad H head (by omega : 2≤k+1) (by omega) (by omega) more
  rw [show k+1-1=k by omega,show k+1-2=k-2+1 by omega,pow_succ] at ceil
  omega

#print axioms spn_third
#print axioms spn_outer

end FiveSeedForest
