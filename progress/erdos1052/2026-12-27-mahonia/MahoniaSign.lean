import LimoniumBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem mhn_sign (y : Y ≡ d*q [MOD B]) (dd : D ≡ d [MOD B])
    (rp : r ≡ p [MOD B]) (X V c : ℕ) :
    (X+15*p*c=V+q → X*D+15*D*(r*c) ≡ V*D+Y [MOD B]) ∧
    (V+q+15*p*c=X → V*D+Y+15*D*(r*c) ≡ X*D [MOD B]) := by
  have a := dd.mul_left X
  have b : V*D+Y ≡ (V+q)*d [MOD B] := by
    rw [add_mul,mul_comm q d]
    exact (dd.mul_left V).add y
  have f : 15*D*(r*c) ≡ 15*p*c*d [MOD B] := by
    rw [show 15*p*c*d=15*d*(p*c) by ring]
    exact (dd.mul_left 15).mul (rp.mul_right c)
  constructor
  · intro eq
    apply (a.add f).trans
    rw [←add_mul,eq]
    exact b.symm
  intro eq
  apply (b.add f).trans
  rw [←add_mul,eq]
  exact a.symm

theorem mhn_lower (bad : PoppyBad e d) (pp : p.Prime) (fac : e=p^2)
    (H : IstData e d (bayWidth d) (bayHeight d) u m q)
    (budget : u+12≤Nat.log 2 e) (rj : R≤bayWidth d)
    (dd : D ≡ d [MOD 2^R]) (rp : r ≡ p [MOD 2^R]) :
    ∃ c : ℕ, 0<c ∧ (15*c)^2≤2^(u-12) ∧
      ((2^u+3)*D+15*D*(r*c) ≡ 2^((u+3)/2)*D+(2^u*D^2+1) [MOD 2^R] ∨
       2^((u+3)/2)*D+(2^u*D^2+1)+15*D*(r*c) ≡ (2^u+3)*D [MOD 2^R]) := by
  obtain ⟨_,_,_,lo,cap,_,_⟩ := jtr_facts bad pp fac H
  have large := (quill_facts bad).2.2.1
  have y : 2^u*D^2+1 ≡ d*q [MOD 2^R] :=
    (((dd.pow 2).mul_left (2^u)).add_right 1).trans (H.lower.main.of_dvd (pow_dvd_pow 2 rj))
  rcases jtr_signed bad pp fac H with ⟨c,res,eq,step⟩|⟨c,res,eq,step⟩
  · refine ⟨c,by split at res <;> omega,?_,Or.inl ((mhn_sign y dd rp _ _ c).1 eq)⟩
    refine kgl_power (x:=m) fac (by omega) ?_ (by omega)
    rw [mul_assoc,mul_comm c,←mul_assoc]
    have := H.upper
    omega
  refine ⟨c,by split at res <;> omega,?_,Or.inr ((mhn_sign y dd rp _ _ c).2 eq)⟩
  refine kgl_power (x:=u) fac (by omega) ?_ (by omega)
  rw [mul_assoc,mul_comm c,←mul_assoc]
  exact step

theorem mhn_upper (H : EndiveRecord e d j h u g m t f x q)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (dv : 120*e∣d-1)
    (lo : 27≤u) (distance : 4*h+2*j+72≤2*e) (bad : e+15<4*h+Nat.log 2 e)
    (rj : R≤j) (dd : D ≡ d [MOD 2^R]) (rp : r ≡ p [MOD 2^R]) :
    ∃ c : ℕ, 0<c ∧ (15*c)^2≤2^(u-12) ∧
      (1+3*2^u)*D+15*D*(r*c) ≡ 2^((u+3)/2)*D+(D^2+2^u) [MOD 2^R] := by
  have sp := H.main.split
  have ux := H.ux
  have sc := H.scale
  have gr := H.grade
  have large := H.large
  have gap : u+38≤m := by omega
  obtain ⟨w,pos,eq,le⟩ := kgl_upper_signed H pp op fac dv lo gap
  refine ⟨8*w,by omega,?_,?_⟩
  · have hi := (lantana_bound H.band).2
    rw [Nat.sub_add_cancel (show 2≤m by omega)] at hi
    refine kgl_power (x:=m) fac (by omega) ?_ (by omega)
    rw [show 15*(8*w)*p=120*(p*w) by ring]
    omega
  have main := H.main.main
  rw [←ux] at main
  have y : D^2+2^u ≡ d*q [MOD 2^R] :=
    ((dd.pow 2).add_right (2^u)).trans (main.of_dvd (pow_dvd_pow 2 rj))
  apply (mhn_sign y dd rp (1+3*2^u) (2^((u+3)/2)) (8*w)).1
  rw [show 15*p*(8*w)=120*(p*w) by ring]
  exact eq

#print axioms mhn_sign
#print axioms mhn_lower
#print axioms mhn_upper

end FiveSeedForest
