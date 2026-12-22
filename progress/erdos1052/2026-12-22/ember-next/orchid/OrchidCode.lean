import OrchidScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def OrchidCode (p b u k z : ℕ) : Prop :=
  let Y := 2^(k+2)
  let C := if b=0 then 1 else 2^u
  ∃ w q : ℕ, z%Y+w+1=2*Y ∧ w^2<4*Y*q ∧ 4*Y*q<w^2+8*Y ∧ q%2=1 ∧
    let L := 2^((u+3)/2)+q
    let R := 1+2^u+2*C
    L≠R ∧ L<30*p^2 ∧ R<30*p^2 ∧ L ≡ R [MOD 30*p]

theorem orchid_odd (a : w^2<4*Y*q) (b : 4*Y*q<w^2+8*Y)
    (c : w^2<4*Y*r) (d : 4*Y*r<w^2+8*Y) (oq : q%2=1) (orr : r%2=1) : q=r := by
  have qr : q<r+2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4*Y))
    rw [mul_add];omega
  have rq : r<q+2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4*Y))
    rw [mul_add];omega
  omega

theorem orchid_collision (pp : p.Prime) (pr : r.Prime) (big : 30<p)
    (lt : p<r) (a : OrchidCode p b u k z) (c : OrchidCode r b u k z) : False := by
  obtain ⟨w,q,eq,l,h,oq,ne,lo,hi,one⟩ := a
  obtain ⟨w',q',eq',l',h',oq',_,_,_,two⟩ := c
  have same : w'=w := by omega
  subst w'
  have same := orchid_odd l h l' h' oq oq'
  subst q'
  have cop : Nat.Coprime (30*p) r := by
    rw [Nat.coprime_mul_iff_left]
    refine ⟨?_,(Nat.coprime_primes pp pr).mpr lt.ne⟩
    apply (pr.coprime_iff_not_dvd.mpr _).symm
    intro dv
    have := Nat.le_of_dvd (by decide : 0<30) dv
    omega
  have rel := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨one,two.of_dvd (dvd_mul_left _ _)⟩
  have more : 30*p^2≤30*p*r := by
    rw [sq,←mul_assoc];exact Nat.mul_le_mul_left _ lt.le
  exact ne (rel.eq_of_lt_of_lt (lo.trans_le more) (hi.trans_le more))

#print axioms orchid_odd
#print axioms orchid_collision

end FiveSeedForest
