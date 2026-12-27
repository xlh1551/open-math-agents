import HalesiaSharp

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure IstData (e d j h u m q : ℕ) : Prop where
  lower : PeonyLower e d j h u q
  band : LantanaBand d j (j-h) (2^j-d) (m-2) q
  eight : d%8=1
  phase : h%4=1
  odd : u%2=1
  scale : 2*m+4*h=e+u+4
  gap : u+3≤2*m
  deep : 3≤m
  upper : q<2^m
  fit : m≤j-h
  room : 82≤j
  height : 41<2^h-1
  res : e%6=1

theorem ist_record (bad : PoppyBad e d) (side : 2*bayWidth d≤e) :
    ∃ u m q, IstData e d (bayWidth d) (bayHeight d) u m q := by
  obtain ⟨_,_,large,width,fail,near⟩ := quill_facts bad
  have growth := (nerine_growth (show 361≤e by omega)).2
  obtain ⟨n,S,D,free,rfl,miss⟩ := bad
  have res : padicValNat 2 n%6=1 := D.residue
  obtain ⟨q,C,m,H,eight,legal,odd,sc,upper⟩ := dill_data D free miss
  have low := ((gardenia_data D free).resolve_left miss.not_ge).2.2.2.2.1
  rcases H with ⟨_,P⟩|⟨_,f,x,_,Q⟩
  · let u := elmDistance (padicValNat 2 n) (2*bayWidth d)
    change u%2=1 at odd
    change 146*u<padicValNat 2 n at width
    change 2*m=u+(padicValNat 2 n+4-4*bayHeight d) at sc
    have split : padicValNat 2 n=2*bayWidth d+u := P.split
    have cap := P.below
    have gain := fern_quotient legal P.big (Nat.odd_iff.mpr (by omega)) P.dvd P.split
      (q:=q) (by rw [show elmDistance d (2^bayWidth d)=2^bayWidth d-d by
                    unfold elmDistance;omega];exact P.first)
    have deep : 3≤m := by
      have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤(u+1)/2 by omega)
      by_contra! early
      have bound := upper.trans_le (Nat.pow_le_pow_right (by decide) (show m≤2 by omega))
      change 49*2^((u+1)/2)<32*q at gain
      omega
    have lim : 2*q+1<2^(2*m+7) := by
      have hi := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show m+1≤2*m+7 by omega)
      rw [pow_succ' 2 m] at hi
      omega
    have K : KalmiaSide (padicValNat 2 n) d (bayWidth d) (bayHeight d) u q 1 :=
      Or.inl ⟨rfl,P⟩
    have band := (lantana_frame K (k:=m-2) (by omega) legal eight near
      (s:=2*m+7) (r:=7) (by omega) (by omega) (by omega) lim le_rfl).1
    have height := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 6≤bayHeight d by omega)
    exact ⟨u,m,q,P,band,eight,jasmine_height D free miss,odd,by omega,by omega,
      deep,upper,by omega,by omega,by omega,res⟩
  have := Q.split
  have := Q.lt
  omega

theorem ist_data (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (small : 2*e<4*bayHeight d+2*bayWidth d+84) :
    ∃ u m q, IstData e d (bayWidth d) (bayHeight d) u m q ∧ m≤43 := by
  obtain ⟨u,m,q,H⟩ := ist_record bad side
  have := H.lower.split
  have := H.scale
  exact ⟨u,m,q,H,by omega⟩

#print axioms ist_record
#print axioms ist_data

end FiveSeedForest
