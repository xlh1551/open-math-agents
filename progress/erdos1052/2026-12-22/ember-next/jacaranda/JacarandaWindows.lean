import JacarandaState

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem jacaranda_ne (legal : Ivy (d-1)) (eight : d%8=1) (oq : Q%2=1) (large : 2*A<Q) (small : Q≤3*A) (cap : Q<2^m)
    (hit : Q*d ≡ A [MOD 2^w]) (ip : 0 < i) (lt : i<j) (top : j+m≤w) :
    (d-1)/2^i%2^m≠(d-1)/2^j%2^m := by
  intro eq
  obtain ⟨a,x,ax,_,xl,dx⟩ := jacaranda_state (m:=m) (i:=i) eight large hit (by omega)
  obtain ⟨b,y,by',_,yl,dy⟩ := jacaranda_state eight large hit top
  have md := (Nat.modEq_zero_iff_dvd.mpr dx).trans (Nat.modEq_zero_iff_dvd.mpr dy).symm
  have same : (d-1)/2^i ≡ (d-1)/2^j [MOD 2^m] := eq
  have xy := ((same.mul_left Q).add_left_cancel md).eq_of_lt_of_lt
    (xl.trans_lt cap) (yl.trans_lt cap)
  subst y
  have size : 1≤m := by by_contra! h;rw [show m=0 by omega,pow_zero] at cap;omega
  obtain ⟨F,eq⟩ := jacaranda_repeat ax by' lt
  have pos : 0<2^(j-i) := by positivity
  have := Nat.le_mul_of_pos_left A pos
  exact jacaranda_forbid (r:=j-i) (F:=F) legal eight oq large small hit
    (by omega) (by omega) (by omega)

attribute [local irreducible] quillAll

theorem jacaranda_windows (path : QuillPath d) (legal : Ivy (d-1)) (eight : d%8=1)
    (oq : Q%2=1) (large : 2*A<Q) (small : Q≤3*A) (cap : Q<2^m) (hit : Q*d ≡ A [MOD 2^w]) :
    w-m≤(quillSamples m).card := by
  let f := fun i : ℕ => (d-1)/2^(i+1)%2^m
  have inj : Set.InjOn f (range (w-m)) := by
    intro i hi j hj eq
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    rcases lt_trichotomy i j with l|l|l
    · exact (jacaranda_ne legal eight oq large small cap hit (Nat.succ_pos i)
        (Nat.succ_lt_succ l) (by omega) eq).elim
    · exact l
    exact (jacaranda_ne legal eight oq large small cap hit (Nat.succ_pos j)
      (Nat.succ_lt_succ l) (by omega) eq.symm).elim
  have sub : (range (w-m)).image f ⊆ quillSamples m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact quill_sample path m (i+1)
  have bound := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at bound

theorem jacaranda_bound (path : QuillPath d) (legal : Ivy (d-1)) (eight : d%8=1)
    (oq : Q%2=1) (large : 2*A<Q) (small : Q≤3*A) (cap : Q<2^m) (hit : Q*d ≡ A [MOD 2^w]) :
    33^m*w≤33^m*m+2^23*40^m := by
  have l := jacaranda_windows path legal eight oq large small cap hit
  have r := Nat.mul_le_mul_left (33^m) (by omega : w≤m+(quillSamples m).card)
  rw [mul_add] at r
  exact r.trans (Nat.add_le_add_left (quill_samples m) _)

#print axioms jacaranda_ne
#print axioms jacaranda_windows
#print axioms jacaranda_bound

end FiveSeedForest
