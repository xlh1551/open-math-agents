import YellowwoodCode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yellow_injective {c : YellowCode} (step : YlangStep D a) (dy : D<2^y)
    (one : YellowFor E D a w y i c) (two : YellowFor E D a w y l c) : i=l := by
  obtain ⟨d,s,r,q,k,F,hi,short,late,low,top,sflag,rflag,key⟩ := one
  obtain ⟨x,u,v,p,m,G,hl,short',late',low',top',sflag',rflag',key'⟩ := two
  have span := yellow_span hl dy E i
  have rev := yellow_span hi dy E l
  obtain ⟨room,cap⟩ := yellow_room late short
  have left := yellow_log F G span room
  have right := yellow_log G F rev (yellow_room late' short').1
  have same : s=u := by omega
  subst u
  have eq := key.trans key'.symm
  have rt := yellow_recover eq (rflag.trans rflag'.symm)
  subst v
  have km := yellow_same F G top top' span rev cap eq
  subst m
  have le := yellow_step step dy
  have link := ylang_second F G step (j:=w) (by omega) (low.trans low'.symm)
  exact Nat.le_antisymm (link.le_of_lt_add (by omega)) (link.symm.le_of_lt_add (by omega))

#print axioms yellow_injective

end FiveSeedForest
