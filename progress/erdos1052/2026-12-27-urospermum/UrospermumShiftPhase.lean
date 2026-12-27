import UrospermumShiftMod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D F K L M P R T X Y a b c d e f h i j k m n o p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_shift_five (H : KalmiaSide e d j h u q C) (odd : Odd e)
    (dm : d ≡ 1 [MOD 5]) (cc : C=2^w) (er : e=2*n+r) (parity : n%2=1)
    (form : q=1+2^u+2^r*C+2^(r/2+(u+3)/2)) :
    (n%4=1 ∧ (r/2+(u+3)/2)%4=(r+w)%4) ∨
    (n%4=3 ∧ (r/2+(u+3)/2)%4=(r+w+1)%4) := by
  let L := r/2+(u+3)/2
  have hit := kalmia_partner H odd dm
  rw [form,cc,←pow_add,←pow_add,←pow_add] at hit
  have rel : 2^(n+L)+2^L+2^(r+w) ≡ 2^(2*n+(r+w)) [MOD 5] := by
    apply Nat.ModEq.add_left_cancel' (1+2^u)
    rw [show 2*n+(r+w)=e+w by omega,
      show n+L=e/2+(u+3)/2 by unfold L;omega]
    unfold L
    convert hit using 1
    ring
  exact uroPrior_lantana_five n L (r+w) parity rel

theorem uro_shift_phase (H : uroPrior_LantanaSides e d j h u q C r t m v b)
    (ou : u%2=1) (orr : r%2=1) (oh : h%2=1) (scale : 2*k+4*h=e+u) (er : e=2*n+r)
    (test : (n%4=1 ∧ (r/2+(u+3)/2)%4=(r+(t-b))%4) ∨
      (n%4=3 ∧ (r/2+(u+3)/2)%4=(r+(t-b)+1)%4)) :
    uroPrior_LantanaPhase k t v C := by
  have key : (k+v+2)%4=(t+n)%4 := by
    have sum : 2*t=u+r+2*v := by
      rcases H with ⟨_,_,_,L⟩|⟨_,_,_,tm,_,eq⟩ <;> omega
    clear H test
    omega
  have shape : (r/2+(u+3)/2)+v=r+(t-b)+1 ∨
      ((r/2+(u+3)/2)=r+(t-b)+1+v ∧ C=1) := by
    rcases H with ⟨cc,_,bt,L⟩|⟨_,_,br,tm,mz,eq⟩
    · rcases L with ⟨tu,mr,ur⟩|⟨tr,mu,ru⟩
      · right;exact ⟨by omega,cc⟩
      left;omega
    left;omega
  clear H er scale oh ou orr
  have pieces : (v%4=3 ∧ C=1 ∧ n%4=1) ∨ (v%4=1 ∧ n%4=1) ∨ (v%4=0 ∧ n%4=3) := by
    generalize r/2+(u+3)/2=L at test shape
    generalize r+(t-b)=B at test shape
    clear key
    rcases test with ⟨hr,h⟩|⟨hr,h⟩ <;> rcases shape with h'|⟨h',hc⟩ <;> omega
  clear test shape
  unfold uroPrior_LantanaPhase
  rcases pieces with ⟨a,c,b'⟩|⟨a,b'⟩|⟨a,b'⟩
  · exact Or.inl ⟨a,c,by omega⟩
  · exact Or.inr (Or.inl ⟨a,by omega⟩)
  exact Or.inr (Or.inr ⟨a,by omega⟩)

theorem uro_shift_exclude (H : KalmiaSide e d j h u q C) (er : e=2*n+r)
    (odd : Odd e) (ou : u%2=1) (oh : h%2=1)
    (legal : Ivy (d-1)) (res : d%8=1) (dm : d ≡ 1 [MOD 15])
    (near : (2^j-d)*2^h≤2*2^j)
    (span : u+r≤s) (room : 3*s<j-h) (deep : s<h)
    (lim : 2*q+1<2^s) (rr : 7≤r) (ht : 4*h≤e+1) (i : ℕ) :
    uroLeft i r u q≠uroRight i r u C := by
  intro qf
  have oe := Nat.odd_iff.mp odd
  have orr : r%2=1 := by omega
  let k := (e+u)/2-2*h
  have scale : 2*k+4*h=e+u := by unfold k;omega
  obtain ⟨band,cle,M,mp,ax,eq⟩ := lantana_frame H scale legal res near span room deep lim rr
  obtain ⟨t,m,v,b,W⟩ := uroPrior_lantana_sides H ou orr
  obtain ⟨P,total,mid,top,upper⟩ := uroPrior_lantana_shape W ou orr rr
  have tv := P.total
  have bt := P.bt
  have va : v≤j-h := by omega
  have guard : b≤j-h := by omega
  have width : v+1+(v+1)≤j := by omega
  have tiny := uroPrior_lantana_tiny (v:=v) (b:=b) lim room (by omega) (by omega)
  obtain ⟨plus,minus⟩ := uroPrior_lantana_equations (q:=q) P mid top
  obtain ⟨pos,neg⟩ := uro_shift_match H odd dm er
  unfold uroLeft uroRight at qf
  split at qf
  · have align := pos qf
    have phase : (k+v+2)%4=t%4 := by
      clear H band W ax eq top qf tiny
      omega
    exact uroPrior_lantana_exclude (e:=e) (h:=h) band P (plus qf) phase guard mp ax eq cle tiny width upper
  have test := uro_shift_five H odd (dm.of_dvd (show 5∣15 by decide)) P.cc er (neg qf) qf
  exact uroPrior_lantana_negative band P (minus qf) va (uro_shift_phase W ou orr oh scale er test)

#print axioms uro_shift_five
#print axioms uro_shift_phase
#print axioms uro_shift_exclude

end FiveSeedForest
