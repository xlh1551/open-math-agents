import UrsiniaPosition

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ursinia_width (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (ap : 0<A) (size : A≤2^p) (res : d ≡ A [MOD 2^w] ∨ 2^w∣d+A) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    u<2*w → w≤u → 4*p+g≤u →
      7≤g ∧ 2*(2^j-d)<3*2^(j-h) ∧
      ∃ k, 7≤k ∧ k≤p ∧ A≤2^k ∧ 121*2^k<128*A ∧ k%2=0 ∧ 4*k+g+6≤u := by
  intro j h u g lo hi cap
  obtain ⟨m,q,H⟩ := sweetpea_data bad side
  rcases res with md|dv
  · obtain ⟨n,X,v,L,Y,T⟩ := tamarisk_label H cap lo hi ap size md
    obtain ⟨_,step,k,high,kp,up,top,ev,dist,_⟩ := ursinia_position bad H T lo ap size cap
    refine ⟨?_,step,k,high,kp,up,top,ev,dist⟩
    have gp : 3≤g := H.gap
    have grade : g+4*h=e+4 := H.grade
    have ou : u%2=1 := Nat.odd_iff.mp H.odd
    have sp : e=2*j+u := H.lower.split
    have rem : g%3≠2 := by
      obtain ⟨N,S,D,free,he,fail⟩ := bad
      have data := gardenia_data D free
      rw [he] at data
      exact (data.resolve_left fail.not_ge).2.2.2.2.2.2.1
    by_contra! small
    have low : e+1=4*h := by omega
    have far : 7*2^(j-h)≤4*(2^j-d) := by
      obtain ⟨N,S,D,free,he,_⟩ := bad
      have edge := (fern_data D free).2
      apply (edge (by omega)).1
      omega
    change 2*(2^j-d)<3*2^(j-h) at step
    omega
  exact False.elim ((sweetpea_bound H lo hi dv size).1.not_ge cap)

#print axioms ursinia_width

end FiveSeedForest
