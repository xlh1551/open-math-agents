import IndigoWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem indigo_above (H : GingerRecord e d j h u g m q k)
    (res : e%6=1) (five : e%5≠0) (near : (2^j-d)*2^h≤2*2^j)
    (large : 8≤a) (cp : 1≤c) (small : c≤15)
    (form : 2^a+c=e) (cl : c≤2^L) : 2*a≤u+3 ∨ 2*a+42≤u+g+2*L := by
  by_contra! bad
  have log := indigo_log (by omega) small form
  have dist := H.dist
  have cap := H.cap
  have sc := H.scale
  have sp := H.witness.lower.split
  have far := H.far
  have big : 512≤2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 9≤a)
  obtain ⟨r,range⟩ := Nat.exists_eq_add_of_le (show a≤u by omega)
  have lo : 3≤r := by omega
  have hi : r+5≤a := by omega
  obtain ⟨t,et,high,main,top,par⟩ := indigo_bounds H large small form range lo hi
  have cases := indigo_rows H res five large cp small form range lo hi (by omega)
    cl (by omega) et high main par
  have band := indigo_band H (by omega) (by omega) near
  exact indigo_exclude H band large form range et main top cases

#print axioms indigo_above

end FiveSeedForest
