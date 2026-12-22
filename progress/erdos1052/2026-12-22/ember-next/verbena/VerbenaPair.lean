import VerbenaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem verbena_pair (bad : PoppyBad e d) (H : Sweetpea e d j h u g m q)
    (T : Tamarisk d j u q w A n X v L Y)
    (lo : u<2*w) (ap : 0<A) (up : A≤2^k) (top : 121*2^k<128*A)
    (ev : k%2=0) (dist : 4*k+g+6≤u) (gp : 7≤g) : Verbena e d u k (A-1) n X := by
  obtain ⟨large,l,y,lp,lt,_,eq,oy,low,high,_⟩ := thistle_data H T (by omega : 4*k+g≤u) lo ap up
  have time := T.time
  have space : 2*k+8≤n := by omega
  have bits : d-1=A-1+2^n*X := by have := T.split;omega
  have small : A-1<2^k := by omega
  have ht : 2^k≤2*(A-1)+1 := by omega
  have dv : 8∣2^n*X := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3≤n)) _
  have zeros : (A-1)%8=0 := by have := H.eight;omega
  obtain ⟨legal,tail⟩ := verbena_word_pair H.legal bits small (by omega)
  refine ⟨by omega,ev,by omega,space,bits,ht,small,zeros,legal,tail,T.ox,
    fun p ok bound => verbena_both bad bits small space ok bound,?_⟩
  intro I b x M inv hit cut limit mw
  have pos := verbena_position bits eq oy (by omega : l<k) (by omega) time H.odd ⟨low,high⟩
  rw [pos] at limit
  rw [pos,Nat.sub_add_cancel ap]
  rw [Nat.sub_add_cancel ap] at inv
  exact verbena_digits H T ap (by have := H.room;omega) (by omega) limit mw inv hit

#print axioms verbena_pair

end FiveSeedForest
