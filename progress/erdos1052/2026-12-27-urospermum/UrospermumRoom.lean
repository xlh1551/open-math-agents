import UrospermumPrior

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D F K L M P R T X Y a b c d e f h i j k n o p q r s u v w x y : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_room (large : 65536≤e) (width : 146*u<e)
    (dist : u=elmDistance e (2*j)) (ht : 4*h≤e+1) (bad : e+15<4*h+Nat.log 2 e)
    (pe : p≤e) (ke : 64*K≤e) (cap : 2^r<2*(p*2^K)) (small : 16*q^2<2^u*e) :
    let s := u+Nat.log 2 e+K+3
    u+r≤s ∧ 3*s<j-h ∧ s<h ∧ 2*q+1<2^s := by
  intro s
  have growth := (nerine_growth (show 361≤e by omega)).2
  have high := Nat.lt_pow_succ_log_self (by decide : 1<2) e
  have rr : r<Nat.log 2 e+1+K+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_succ' 2 (Nat.log 2 e+1+K),pow_add 2 (Nat.log 2 e+1) K]
    exact cap.trans_le (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (pe.trans high.le)))
  have qq : q<2^(u+Nat.log 2 e+1) := by
    rw [add_assoc,pow_add 2 u]
    have := Nat.le_self_pow (by decide : 2≠0) q
    exact (show q<2^u*e by omega).trans_le (Nat.mul_le_mul_left _ high.le)
  have lim : 2*q+1<2^s := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show u+Nat.log 2 e+1+2≤s by unfold s;omega))
    rw [pow_add 2 (u+Nat.log 2 e+1)]
    omega
  unfold elmDistance at dist
  unfold s at *
  exact ⟨by omega,by omega,by omega,lim⟩

theorem uro_no_exact (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (fac : e=p*r) (proper : 1<r) (ke : 64*K≤e) (cap : 2^r<2*(p*2^K)) :
    ¬uroPrior_KalmiaExact p r u q C := by
  intro eq
  obtain ⟨_,_,large,width,_,near⟩ := quill_facts bad
  rw [←dist] at width
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have ou : u%2=1 := by unfold elmDistance at dist;omega
  have rr := uroPrior_kalmia_factor res (no_five_index D) fac proper
  have pe : p≤padicValNat 2 n := Nat.le_of_dvd (by omega) ⟨r,fac⟩
  have ht := fern_candidate D free
  obtain ⟨_,path,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  obtain ⟨_,df,eight⟩ := jade_small_mod dv (kalmia_limit side).1
  have dm := df.of_dvd (show 5∣15 by decide)
  have oh := Nat.odd_iff.mp (camellia_leaf D free).2.2
  obtain ⟨span,room,deep,lim⟩ :=
    uro_room large width dist ht fail pe ke cap (oncPrior_kalmia_small side fail (by omega))
  exact uroPrior_lantana_both side eq fac odd ou oh (wattle_ivy path) eight dm near span room deep lim rr ht

def uroLeft (s r u q : ℕ) := if s=0 then 2^(r/2+(u+3)/2)+q else q

def uroRight (s r u C : ℕ) :=
  if s=0 then 1+2^u+2^r*C else 1+2^u+2^r*C+2^(r/2+(u+3)/2)

theorem uro_sign (side : KalmiaSide e d j h u q C) (odd : Odd e) (large : 6≤e)
    (dv : 120*e∣d-1) (pp : p.Prime) (fac : e=p*r) (rr : 7≤r)
    (ne : ¬uroPrior_KalmiaExact p r u q C) :
    ∃ s : ℕ, s<2 ∧ uroLeft s r u q ≡ uroRight s r u C [MOD 8*p] ∧
      uroLeft s r u q≠uroRight s r u C := by
  obtain ⟨op,orr⟩ := Nat.odd_mul.mp (show Odd (p*r) from fac ▸ odd)
  obtain ⟨de,df,eight⟩ := jade_small_mod dv (kalmia_limit side).1
  have dp := de.of_dvd (show p∣e from ⟨r,fac⟩)
  obtain ⟨left,right⟩ := uroPrior_kalmia_match side op orr fac (df.of_dvd (show 3∣15 by decide))
  obtain ⟨xp,yp⟩ := uroPrior_kalmia_mod8 (C:=C) rr (kalmia_eight side odd large eight)
  have cop : Nat.Coprime 8 p := (Nat.coprime_two_left.mpr op).pow_left 3
  rcases istPrior_jade_sign pp op with ⟨cl,sig⟩|⟨cl,sig⟩
  · refine ⟨0,by decide,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨xp,hlsPrior_kalmia_pos side op orr fac dp sig⟩,?_⟩
    intro eq
    have := left eq
    exact ne (Or.inl ⟨by omega,eq⟩)
  refine ⟨1,by decide,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨yp,uroPrior_kalmia_neg side op orr fac dp sig⟩,?_⟩
  intro eq
  have := right eq
  exact ne (Or.inr ⟨by omega,eq⟩)

#print axioms uro_room
#print axioms uro_no_exact
#print axioms uro_sign

end FiveSeedForest
