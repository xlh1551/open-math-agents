import XanthorhizaSign

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem xrh_weak (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (upper : e<2*bayWidth d) (pp : p.Prime) (fac : e=p*r)
    (er : e+u+i=2*N+k) (endpt : i=0 ∨ k=0) (cap : k≤u+35)
    (phase : 2^N ≡ 1 [MOD p] ∨ 2^N+1 ≡ 0 [MOD p]) :
    4*bayHeight d+(2*Nat.log 2 p+13)≤e+(u+2*i)+15 := by
  by_contra! miss
  obtain ⟨q,C,l,side,res,legal,ou,scale,small⟩ :=
    vls_grade (t:=i+3) (K:=0) bad dist pp (by omega)
  obtain ⟨_,s,_,md,_,lt,le⟩ :=
    xrh_relation bad dist upper fac side res legal ou scale er endpt cap phase
  obtain ⟨c,hc,eq⟩ := hlsPrior_jade_difference lt md.symm
  have := Nat.le_mul_of_pos_right p hc
  rw [pow_add,pow_zero,mul_one,show 2^i*2^3*q=8*(2^i*q) by ring] at small
  omega

theorem xrh_data_negative {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p*r)
    (per : L=p-1 ∨ ∃ D, WhgPeriod p D L) (shift : r+t=m*L) :
    let e := padicValNat 2 n
    let u := elmDistance e (2*bayWidth d)
    let W := u+2*(t-u)
    4*bayHeight d+min (Nat.log 2 e+W) (2*Nat.log 2 p+(if t+2≤u then 19 else 13))≤e+W+15 := by
  intro e u W
  by_contra! miss
  have bad : PoppyBad e d := ⟨n,S,H,free,rfl,by omega⟩
  split at miss
  · have pos := (xrh_negative (u:=u) (K:=0) bad rfl upper pp fac per shift (by omega)).2.1
    omega
  obtain ⟨oe,N,span,phase⟩ := xrh_phase bad pp fac per m
  have er : e+u+(t-u)=2*N+(u-t) := by omega
  have := xrh_weak bad rfl upper pp fac er (by omega) (by omega) phase
  omega

theorem xrh_data_positive {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p*r)
    (per : L=p-1 ∨ ∃ D, WhgPeriod p D L) (shift : r=m*L+t) (tt : 1≤t) (cap : t≤35) :
    let e := padicValNat 2 n
    let u := elmDistance e (2*bayWidth d)
    4*bayHeight d+min (Nat.log 2 e+u) (2*Nat.log 2 p+19)≤e+u+15 := by
  intro e u
  by_contra! miss
  have bad : PoppyBad e d := ⟨n,S,H,free,rfl,by omega⟩
  have pos := (xrh_positive (u:=u) (K:=0) bad rfl upper pp fac per shift tt cap (by omega)).2.1
  omega

theorem xrh_point_examples {S : Finset ℕ} (H : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p*r)
    (shape : r+8=3*p ∨ (p%8=1 ∧ r+5=7*(p/2)) ∨ (p%8=1 ∧ r=7*(p/2)+1))
    (width : elmDistance (padicValNat 2 n) (2*bayWidth d)≤15) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  have pos := pp.pos
  have rp : 1≤r := by
    by_contra! zero
    rw [show r=0 by omega,mul_zero] at fac
    have := H.residue
    omega
  have up : 1≤elmDistance (padicValNat 2 n) (2*bayWidth d) := by unfold elmDistance;omega
  rcases shape with shape|⟨res,shift⟩|⟨res,shift⟩
  · have shift : r+5=3*(p-1) := by omega
    have lim := vls_small (b:=2) pp fac shift rp (by decide)
    have hit := xrh_data_negative H free upper pp fac (Or.inl rfl) shift
    dsimp only at hit
    split at hit <;> omega
  · have per := whg_half pp res
    have lim := whg_small (b:=2) (m:=7) (t:=5) pp fac per rp (by omega) (by decide) (by decide)
    have hit := xrh_data_negative H free upper pp fac (Or.inr ⟨1,per⟩) shift
    dsimp only at hit
    split at hit <;> omega
  have per := whg_half pp res
  have lim := whg_small (b:=2) pp fac per rp shift.le (by decide) (by decide)
  have hit := xrh_data_positive H free upper pp fac (Or.inr ⟨1,per⟩) shift (by decide) (by decide)
  omega

#print axioms xrh_weak
#print axioms xrh_data_negative
#print axioms xrh_data_positive
#print axioms xrh_point_examples

end FiveSeedForest
