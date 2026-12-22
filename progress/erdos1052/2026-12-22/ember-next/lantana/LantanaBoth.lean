import LantanaFrame

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_both (H : KalmiaSide e d j h u q C)
    (exactq : KalmiaExact p r u q C) (fac : e=p*r)
    (odd : Odd e) (ou : u%2=1) (oh : h%2=1)
    (legal : Ivy (d-1)) (res : d%8=1) (dm : d ≡ 1 [MOD 5])
    (near : (2^j-d)*2^h≤2*2^j)
    (span : u+r≤s) (room : 3*s<j-h) (deep : s<h)
    (lim : 2*q+1<2^s) (rr : 7≤r) (ht : 4*h≤e+1) : False := by
  have ord := (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).2
  have orr := Nat.odd_iff.mp ord
  have oe := Nat.odd_iff.mp odd
  let k := (e+u)/2-2*h
  have scale : 2*k+4*h=e+u := by unfold k;omega
  obtain ⟨band,cle,M,mp,ax,eq⟩ := lantana_frame H scale legal res near span room deep lim rr
  obtain ⟨t,m,v,b,W⟩ := lantana_sides H ou orr
  obtain ⟨P,total,mid,top,upper⟩ := lantana_shape W ou orr rr
  have tv := P.total
  have bt := P.bt
  have va : v≤j-h := by omega
  have guard : b≤j-h := by omega
  have width : v+1+(v+1)≤j := by omega
  have tiny := lantana_tiny (v:=v) (b:=b) lim room (by omega) (by omega)
  obtain ⟨plus,minus⟩ := lantana_equations (q:=q) P mid top
  rcases exactq with ⟨cl,qf⟩|⟨cl,qf⟩
  · have er : e%8=r%8 := by rw [fac,Nat.mul_mod p r,cl,one_mul,Nat.mod_mod]
    have phase : (k+v+2)%4=t%4 := by
      clear H band W ax eq top qf tiny
      omega
    exact lantana_exclude (e:=e) (h:=h) band P (plus qf) phase guard mp ax eq cle tiny width upper
  have test := lantana_sign H odd dm P.cc qf fac cl ord
  exact lantana_negative band P (minus qf) va (lantana_phase W ou orr oh scale fac cl test)

#print axioms lantana_both

end FiveSeedForest
