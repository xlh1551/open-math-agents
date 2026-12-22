import ZauschneriaCombined

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem az_lower (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q) :
    2*u^2+4*u*padicValNat 2 (d-1)<(3*e+u)*g := by
  by_cases large : 2*g<u
  · have out := za_combined (P:=1) (Q:=1) (r:=0) bad H large
      (.inl (by simpa using H.upper.le)) (by decide) (by simp)
    simpa using out
  have dp := H.lower.big
  have hit : 2^padicValNat 2 (d-1)∣d-1 :=
    (padicValNat_dvd_iff_le (by omega : d-1≠0)).mpr le_rfl
  have limit := glad_bound bad H hit
  have split := H.lower.split
  have near := (quill_facts bad).2.2.2.1
  unfold elmDistance at near
  have cap := H.scale
  have gp := H.gap
  nlinarith only [Nat.mul_le_mul_left u (by omega : u≤2*g),
    Nat.mul_le_mul_left u (show 2*padicValNat 2 (d-1)≤u+g by omega),
    Nat.mul_lt_mul_of_pos_right (by omega : 146*u<e) (show 0<g by omega),
    Nat.zero_le (u*g)]

theorem az_upper (bad : PoppyBad e d) (side : e<2*bayWidth d)
    (dist : u=elmDistance e (2*bayWidth d)) (gap : g=e+4-4*bayHeight d) :
    2*u^2+4*u*padicValNat 2 (d-1)<(3*e+u)*g := by
  obtain ⟨pr,_,_,near,_⟩ := quill_facts bad
  rw [←dist] at near
  have dp := pr.one_lt
  have hit : 2^padicValNat 2 (d-1)∣d-1 :=
    (padicValNat_dvd_iff_le (by omega : d-1≠0)).mpr le_rfl
  have lt : d<2^bayWidth d := Nat.lt_pow_succ_log_self (by decide) _
  have val := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_of_dvd (show 0<d-1 by omega) hit).trans_lt ((Nat.sub_le _ _).trans_lt lt))
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,_,gp,_,_,upper,_,edge⟩ := (gardenia_data D free).resolve_left fail.not_ge
  rw [←gap] at gp upper
  rw [←dist] at upper
  have ug := upper side
  have res := D.residue
  have high : 5≤g := by
    by_contra! low
    have eq : padicValNat 2 n+1=4*bayHeight d := by omega
    have := (edge eq).1
    omega
  unfold elmDistance at dist
  have up : 0<u := by omega
  have cmp : 15*u≤21*g := by omega
  nlinarith only [Nat.mul_le_mul_right (padicValNat 2 n) cmp,
    Nat.mul_lt_mul_of_pos_right near up,
    Nat.mul_le_mul_right u (show 2*padicValNat 2 (d-1)≤padicValNat 2 n+u by omega),
    Nat.zero_le (u*g)]

theorem az_all (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) :
    2*u^2+4*u*padicValNat 2 (d-1)<(3*e+u)*g := by
  rcases lt_or_ge e (2*bayWidth d) with side|side
  · exact az_upper bad side dist gap
  obtain ⟨k,q,H⟩ := sweetpea_data bad side
  rw [show e-2*bayWidth d=u by unfold elmDistance at dist;omega,←gap] at H
  exact az_lower bad H

theorem az_data (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (large : 2*g<u) :
    ∃ k q, Sweetpea e d (bayWidth d) (bayHeight d) u g k q ∧
      ∀ {P Q r : ℕ}, MuWeight P Q q k g → 0<Q →
      2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1) →
      2*u^2+4*u*padicValNat 2 (d-1)+12*u*r<(3*e+u)*g := by
  obtain ⟨_,k,q,H,_⟩ := mu_data bad dist gap large
  exact ⟨k,q,H,fun wt qp sav => za_combined bad H large wt qp sav⟩

#print axioms az_lower
#print axioms az_upper
#print axioms az_all
#print axioms az_data

end FiveSeedForest
