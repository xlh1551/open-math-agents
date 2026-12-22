import LupineParity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lup_big (bad : PoppyBad e d) (fac : e=p*r) (limit : r≤4*p) : 363≤p := by
  have big : 524599≤e := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise D free small)
  by_contra! small
  have cmp : p*r≤362*(4*362) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem lup_minus (large : 363≤p) (three : 3≤c) (base : 4≤X)
    (qp : 2≤q) (link : B*X=2*V^2)
    (gap : 2*(↑(c*p):ℤ)+X*q≤X+2*((V:ℤ)- -1)^2) :
    66*c*p≤35*(B*X) := by
  have le : (2:ℤ)*X≤X*q := by
    exact_mod_cast (show 2*X≤X*q by rw [mul_comm];exact Nat.mul_le_mul_left _ qp)
  have high : 33≤V := by
    by_contra! sm
    have cmp := Nat.mul_le_mul three large
    have cap := Nat.pow_le_pow_left (show V+1≤33 by omega) 2
    rw [sub_neg_eq_add,Nat.cast_mul] at gap
    have val : ((V:ℤ)+1)^2≤33^2 := by exact_mod_cast cap
    linarith only [gap,val,le,show (4:ℤ)≤X by exact_mod_cast base,
      show (3:ℤ)*363≤c*p by exact_mod_cast cmp]
  have hi : (33:ℤ)≤V := by exact_mod_cast high
  have bd : 66*(c:ℤ)*p≤35*(2*(V:ℤ)^2) := by
    push_cast at gap
    nlinarith only [gap,le,show (4:ℤ)≤X by exact_mod_cast base,hi]
  rw [link]
  exact_mod_cast bd

theorem lup_plus (qp : 2≤q) (vp : 1≤V) (link : B*X=2*V^2)
    (gap : 2*(↑(c*p):ℤ)+X*q≤X+2*((V:ℤ)-1)^2) :
    2*c*p≤B*X := by
  have le : (2:ℤ)*X≤X*q := by
    exact_mod_cast (show 2*X≤X*q by rw [mul_comm];exact Nat.mul_le_mul_left _ qp)
  rw [link]
  push_cast at gap
  have bd : 2*(c:ℤ)*p≤2*(V:ℤ)^2 := by
    nlinarith only [gap,le,show (1:ℤ)≤V by exact_mod_cast vp,show (0:ℤ)≤X by positivity]
  exact_mod_cast bd

#print axioms lup_big
#print axioms lup_minus
#print axioms lup_plus

end FiveSeedForest
