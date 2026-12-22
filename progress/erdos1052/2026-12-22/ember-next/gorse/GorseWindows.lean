import GorseState

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem gorse_ne (legal : Ivy (d-1)) (eight : d%8=1) (odd : A%2=1) (gt : 2*A≤Q) (cap : Q<2^m)
    (hit : 2^w∣Q*d+A) (ip : 0 < i) (lt : i<j) (top : j+m≤w) :
    (d-1)/2^i%2^m≠(d-1)/2^j%2^m := by
  intro eq
  obtain ⟨a,x,ax,_,xl,dx⟩ := gorse_state (m:=m) eight odd gt hit ip (by omega)
  obtain ⟨b,y,by',_,yl,dy⟩ := gorse_state eight odd gt hit (ip.trans lt) top
  have md := (Nat.modEq_zero_iff_dvd.mpr dx).trans (Nat.modEq_zero_iff_dvd.mpr dy).symm
  have same : (d-1)/2^i ≡ (d-1)/2^j [MOD 2^m] := eq
  have xy := ((same.mul_left Q).add_left_cancel md).eq_of_lt_of_lt
    (xl.trans_lt cap) (yl.trans_lt cap)
  subst y
  have size : 1≤m := by by_contra! h;rw [show m=0 by omega,pow_zero] at cap;omega
  exact gorse_period legal eight odd gt hit (by omega : 0<j-i) (by omega)
    (gorse_repeat ax by' lt)

attribute [local irreducible] quillAll

theorem gorse_windows (path : QuillPath d) (legal : Ivy (d-1)) (eight : d%8=1)
    (odd : A%2=1) (gt : 2*A≤Q) (cap : Q<2^m) (hit : 2^w∣Q*d+A) :
    w-m≤(quillSamples m).card := by
  let f := fun i : ℕ => (d-1)/2^(i+1)%2^m
  have inj : Set.InjOn f (range (w-m)) := by
    intro i hi j hj eq
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    rcases lt_trichotomy i j with l|l|l
    · exact (gorse_ne legal eight odd gt cap hit (Nat.succ_pos i)
        (Nat.succ_lt_succ l) (by omega) eq).elim
    · exact l
    exact (gorse_ne legal eight odd gt cap hit (Nat.succ_pos j)
      (Nat.succ_lt_succ l) (by omega) eq.symm).elim
  have sub : (range (w-m)).image f ⊆ quillSamples m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact quill_sample path m (i+1)
  have bound := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at bound

theorem gorse_bound (path : QuillPath d) (legal : Ivy (d-1)) (eight : d%8=1)
    (odd : A%2=1) (gt : 2*A≤Q) (cap : Q<2^m) (hit : 2^w∣Q*d+A) :
    33^m*w≤33^m*m+2^23*40^m := by
  have l := gorse_windows path legal eight odd gt cap hit
  have r := Nat.mul_le_mul_left (33^m) (by omega : w≤m+(quillSamples m).card)
  rw [mul_add] at r
  exact r.trans (Nat.add_le_add_left (quill_samples m) _)

#print axioms gorse_ne
#print axioms gorse_windows
#print axioms gorse_bound

end FiveSeedForest
