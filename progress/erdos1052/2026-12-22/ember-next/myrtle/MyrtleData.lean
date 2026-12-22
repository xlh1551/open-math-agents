import MyrtleExclude

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem myrtle_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (rp : r.Prime) (fac : padicValNat 2 n=p*r)
    (near : p<r) (gap : r=p+g) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    2^(2*g)≤2*p →
    (2^(u+g)≤2*p ∨ (2*j≤e ∧ 2^(u+3*g)≤2*p^2)) →
    4*h+Nat.log 2 e≤e+15 := by
  intro e j h u tt win
  by_contra no
  have bad : e+15<4*h+Nat.log 2 e := Nat.lt_of_not_ge no
  have res : e%6=1 := D.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold u elmDistance;omega
  have mr : (p*r)%6=1 := by rw [←fac];exact res
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  obtain ⟨dg,gg⟩ := myrtle_distance fac res gap (by omega)
  obtain ⟨dp,_,dv⟩ := (camellia_residue D free).resolve_left no
  obtain ⟨F,m,_,val,_,mm,least,_,w,ht,_⟩ := camellia_decode D free
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  rw [val,←w,←ht] at H
  change KalmiaSide e d j h u q C at H
  obtain ⟨one,two⟩ := myrtle_pair H pp rp op orr fac gap (jade_small_mod dv dp.pos).1
  have small : 16*q^2<2^u*(p*r) := by
    rw [←fac];exact kalmia_small H bad (by omega)
  have sqm : (2^g)^2≤2*p := by rw [←pow_mul,mul_comm g 2];exact tt
  have alt : C=1 ∨ C=2^u := H.imp And.left And.left
  obtain ⟨c,ct,cu⟩ : ∃ c, C=2^c ∧ c≤u := by
    rcases alt with l|r
    · exact ⟨0,l,by omega⟩
    exact ⟨u,r,le_rfl⟩
  refine myrtle_exclude near pp.pos op mr gap dg ou ct cu alt sqm ?_ ?_ small one two
  · rcases win with lo|⟨lo,_⟩
    · rw [pow_add] at lo
      exact (Nat.mul_le_mul_right _ (kalmia_limit H).2.1).trans lo
    have low : C=1 := by
      rcases H with ⟨cc,_⟩|⟨_,f,x,_,W⟩
      · exact cc
      have := W.split
      have := W.lt
      omega
    rw [low,one_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (show g≤2*g by omega)).trans tt
  rcases win with lo|⟨_,lo⟩
  · exact myrtle_window ou (by omega) tt lo
  rw [←pow_mul,←pow_add,mul_comm g 3]
  exact lo

#print axioms myrtle_data

end FiveSeedForest
