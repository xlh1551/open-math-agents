import XanthorhizaSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem xrh_relation (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (upper : e<2*bayWidth d) (fac : e=p*r)
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (res : d%8=1) (legal : Ivy (d-1)) (ou : u%2=1) (scale : 2*l+4*bayHeight d=e+u+4)
    (er : e+u+i=2*N+k) (endpt : i=0 ∨ k=0) (cap : k≤u+35)
    (phase : 2^N ≡ 1 [MOD p] ∨ 2^N+1 ≡ 0 [MOD p]) :
    C=2^u ∧ ∃ s : ℕ, s<2 ∧ xrhLeft s i k q ≡ xrhRight s i k u [MOD p] ∧
      (i=0 → 2≤k → xrhLeft s i k q ≡ xrhRight s i k u [MOD 8*p]) ∧
      xrhRight s i k u<xrhLeft s i k q ∧ xrhLeft s i k q≤xrhRight s i k u+2^i*q := by
  have ce : C=2^u := by
    rcases side with ⟨_,low⟩|⟨eq,_⟩
    · have := low.split
      omega
    exact eq
  subst C
  have big := xrh_upper bad dist side res legal scale upper
  have large := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have oe := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have op := (Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)).1
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  have de := (jade_small_mod dv (kalmia_limit side).1).1
  have dp := de.of_dvd (show p∣padicValNat 2 n from ⟨r,fac⟩)
  obtain ⟨s,hs,md⟩ := xrh_mod side odd ou dp er phase
  refine ⟨rfl,s,hs,md,?_,xrh_exclude big endpt cap s⟩
  rintro rfl hk
  have cop : Nat.Coprime 8 p := (Nat.coprime_two_left.mpr op).pow_left 3
  have eight := xrh_eight (kalmia_eight side odd (by omega) res) (by omega) hk s
  exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨eight,md⟩

theorem xrh_sign (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (upper : e<2*bayWidth d) (pp : p.Prime) (fac : e=p*r)
    (er : e+u+i=2*N+k) (endpt : i=0 ∨ k=0) (cap : k≤u+35)
    (phase : 2^N ≡ 1 [MOD p] ∨ 2^N+1 ≡ 0 [MOD p])
    (fail : e+(u+2*i)+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    (i=0 → 2≤k → 0<K) ∧ ∃ q, KalmiaSide e d (bayWidth d) (bayHeight d) u q (2^u) ∧
      ∃ s : ℕ, s<2 ∧ UroSigned K p (xrhLeft s i k q) (xrhRight s i k u) := by
  obtain ⟨q,C,l,side,res,legal,ou,scale,small⟩ := vls_grade bad dist pp fail
  obtain ⟨rfl,s,hs,md,eight,lt,le⟩ :=
    xrh_relation bad dist upper fac side res legal ou scale er endpt cap phase
  have hx := le.trans_lt (Nat.add_lt_add_left small (xrhRight s i k u))
  have hy : xrhRight s i k u<xrhLeft s i k q+8*(p*2^K) := by omega
  exact ⟨fun zero hk => vls_nonzero (eight zero hk) lt.ne' hx hy,
    q,side,s,hs,vls_difference md lt.ne' hx hy⟩

theorem xrh_negative (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (upper : e<2*bayWidth d) (pp : p.Prime) (fac : e=p*r)
    (per : L=p-1 ∨ ∃ D, WhgPeriod p D L) (shift : r+t=m*L)
    (fail : e+(u+2*(t-u))+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    t%2=1 ∧ (t+2≤u → 0<K) ∧ ∃ q, KalmiaSide e d (bayWidth d) (bayHeight d) u q (2^u) ∧
      ∃ s : ℕ, s<2 ∧ UroSigned K p (xrhLeft s (t-u) (u-t) q) (xrhRight s (t-u) (u-t) u) := by
  obtain ⟨oe,N,span,phase⟩ := xrh_phase bad pp fac per m
  have er : e+u+(t-u)=2*N+(u-t) := by omega
  obtain ⟨pos,hit⟩ := xrh_sign bad dist upper pp fac er (by omega) (by omega) phase fail
  exact ⟨by omega,fun _ => pos (by omega) (by omega),hit⟩

theorem xrh_positive (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (upper : e<2*bayWidth d) (pp : p.Prime) (fac : e=p*r)
    (per : L=p-1 ∨ ∃ D, WhgPeriod p D L) (shift : r=m*L+t) (tt : 1≤t) (cap : t≤35)
    (fail : e+u+15<4*bayHeight d+(2*Nat.log 2 p+2*K+19)) :
    t%2=1 ∧ 0<K ∧ ∃ q, KalmiaSide e d (bayWidth d) (bayHeight d) u q (2^u) ∧
      ∃ s : ℕ, s<2 ∧ UroSigned K p (uroLeft s t u q) (uroRight s t u (2^u)) := by
  obtain ⟨oe,N,span,phase⟩ := xrh_phase bad pp fac per m
  have er : e+u+0=2*N+(t+u) := by omega
  have ot : t%2=1 := by omega
  have ou : u%2=1 := by unfold elmDistance at dist;omega
  obtain ⟨pos,q,side,s,hs,hit⟩ :=
    xrh_sign (K:=K) bad dist upper pp fac er (Or.inl rfl) (by omega) phase (by omega)
  refine ⟨ot,pos rfl (by omega),q,side,s,hs,?_⟩
  simpa only [xrhLeft,xrhRight,uroLeft,uroRight,zero_add,pow_zero,one_mul,
    show (t+u)/2+1=t/2+(u+3)/2 by omega,pow_add 2 t u] using hit

#print axioms xrh_relation
#print axioms xrh_sign
#print axioms xrh_negative
#print axioms xrh_positive

end FiveSeedForest
