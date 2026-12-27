import VallisneriaExclusion

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem vls_negative_size (side : KalmiaSide e d j h u q C) (pp : p.Prime)
    (ou : u%2=1) (tt : 1≤t) (small : 2^t*q<8*(p*2^K))
    (cap : u+t≤Nat.log 2 p+K) (s : ℕ) :
    vlsLeft s t u q<vlsRight s t u C+8*(p*2^K) ∧
      vlsRight s t u C<vlsLeft s t u q+8*(p*2^K) := by
  have low : 2^t*2^u≤p*2^K := by
    rw [←pow_add]
    exact vls_power pp (by omega)
  have fp : 0<2^(t/2+(u+3)/2) := by positivity
  obtain ⟨ff,top⟩ := vls_sum (kalmia_limit side).2.1 ou tt
  unfold vlsLeft vlsRight
  split <;> constructor <;> omega

theorem vls_negative (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (pp : p.Prime) (fac : e=p*r) (shift : r+t=m*(p-1)) (tt : 1≤t)
    (cap : u+t≤Nat.log 2 p+K)
    (fail : e+(u+2*t)+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    ∃ q C, KalmiaSide e d (bayWidth d) (bayHeight d) u q C ∧
      ∃ s : ℕ, s<2 ∧ UroSigned K p (vlsLeft s t u q) (vlsRight s t u C) := by
  obtain ⟨q,C,l,side,res,legal,ou,scale,small⟩ := vls_grade bad dist pp fail
  obtain ⟨_,s,hs,md⟩ := vls_sign bad side pp fac shift
  have ne := vls_exclude bad dist side res legal ou scale tt s
  obtain ⟨hx,hy⟩ := vls_negative_size side pp ou tt small cap s
  exact ⟨q,C,side,s,hs,vls_difference md ne hx hy⟩

#print axioms vls_negative_size
#print axioms vls_negative

end FiveSeedForest
