import HeliotropePlace

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Ixia (d Y w u v L s i f : ℕ) : Prop where
  dp : 1≤d
  od : d%2=1
  legal : Ivy (d-1)
  iy : Ivy Y
  vp : 4≤v
  vr : v%4=0
  vl : v<L
  lr : L%4=1
  ou : u%2=1
  os : s%2=1
  ir : i%4=1
  of' : f%2=1
  sv : (s:ℤ)=1+2^i*f
  iw : 2*(L+i)<w
  yf : 2^(w-(L+i))∣Y/2^(L+i)+1+f
  more : f=1 ∨ ∃ j c : ℕ, j%4=1 ∧ c%2=1 ∧ (f:ℤ)=1+2^j*c
  base : (1+2^v)*(d:ℤ)-1 ≡ 2^u*(d:ℤ)^2-2^L*s*d [ZMOD 2^w]

theorem ixia_data (H : FuchsiaGap D Y w u z v L s i f) :
    Ixia (D+1) Y w u v L s i f := by
  refine ⟨by omega,by have := H.ed;omega,by simpa using H.legal,H.iy,H.vp,H.vr,H.vl,H.lr,
    H.ou,H.os,H.ir,H.of',by exact_mod_cast H.sv,H.iw,H.yf,?_,?_⟩
  · rcases H.more with eq|⟨j,c,jr,co,fv⟩
    · exact Or.inl eq
    exact Or.inr ⟨j,c,jr,co,by exact_mod_cast fv⟩
  have hit := H.root
  rw [H.val] at hit
  have md := Int.natCast_modEq_iff.mpr hit
  push_cast at md ⊢
  convert md.sub_right (1+2^L*(s:ℤ)*(D+1)) using 1 <;> ring

theorem ixia_place (H : Ixia d Y w u v L s i f) (kr : k%4≠0)
    (ord : GalVal k ((1+2^v)*(d:ℤ)-1)) : ∃ r x, Helio d k v r x := by
  have hit : GalVal k ((1+2^v)*((↑(d-1):ℤ)+1)-1) := by
    rw [←Nat.cast_add_one,Nat.sub_add_cancel H.dp]
    exact ord
  simpa only [Nat.sub_add_cancel H.dp] using helio_place H.legal H.vp H.vr kr hit

theorem ixia_dmod (ord : GalVal k ((1+2^v)*(d:ℤ)-1)) (le : v≤k) :
    (d:ℤ) ≡ 1 [ZMOD 2^v] := by
  have h := (gal_zero ord le).add_right 1
  rw [sub_add_cancel,zero_add] at h
  have g := (gal_one v (le_refl v)).mul_right (d:ℤ)
  rw [one_mul] at g
  exact g.symm.trans h

#print axioms ixia_data
#print axioms ixia_place
#print axioms ixia_dmod

end FiveSeedForest
