import VerbenaPair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem verbena_result (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (ap : 0<A) (size : A≤2^p) (res : d ≡ A [MOD 2^w] ∨ 2^w∣d+A) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    u<2*w → w≤u → 4*p+g≤u →
      ∃ k n X, k≤p ∧ 121*2^k<128*A ∧ Verbena e d u k (A-1) n X := by
  intro j h u g lo hi cap
  obtain ⟨gp,_,k,_,kp,up,top,ev,dist⟩ := ursinia_width bad side ap size res lo hi cap
  obtain ⟨m,q,H⟩ := sweetpea_data bad side
  rcases res with md|dv
  · obtain ⟨n,X,v,L,Y,T⟩ := tamarisk_label H cap lo hi ap size md
    exact ⟨k,n,X,kp,top,verbena_pair bad H T lo ap up top ev dist gp⟩
  exact False.elim ((sweetpea_bound H lo hi dv size).1.not_ge cap)

#print axioms verbena_result

end FiveSeedForest
