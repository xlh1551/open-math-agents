import ZygadenusPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zyg_upper (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (upper : e<2*bayWidth d) :
    ∃ q l, KalmiaSide e d (bayWidth d) (bayHeight d) u q (2^u) ∧
      Ivy (d-1) ∧ d%8=1 ∧ u%2=1 ∧ 2^36*2^u<q ∧ q<2^l ∧
      2*l+4*bayHeight d=e+u+4 := by
  have keep := bad
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  subst u
  obtain ⟨q,C,l,side,res,legal,ou,scale,small⟩ := dill_data D free fail
  let v := elmDistance (padicValNat 2 n) (2*bayWidth d)
  have ce : C=2^v := by
    rcases side with ⟨_,lo⟩|⟨eq,_⟩
    · have := lo.split
      omega
    exact eq
  subst C
  have sc : 2*l+4*bayHeight d=padicValNat 2 n+v+4 := by unfold v;omega
  have large := xrh_upper keep rfl side res legal sc upper
  exact ⟨q,l,side,legal,res,ou,large,small,sc⟩

theorem zyg_large (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (side : KalmiaSide e d (bayWidth d) (bayHeight d) u q C)
    (fac : e=p*r) (er : e=2*N+t) (tt : 7≤t) (cap : 2^t≤2^42+120*p)
    (z : ℕ) : uroLeft z t u q≠uroRight z t u C := by
  obtain ⟨odd,op,_,dm,_⟩ := ybl_dmod bad fac
  obtain ⟨_,_,large,width,_,near⟩ := quill_facts bad
  rw [←dist] at width
  have pe : p≤e := Nat.le_of_dvd (by omega) ⟨r,fac⟩
  have ceil : 2^t<2*(p*2^43) := by have := Nat.odd_iff.mp op;omega
  have ou : u%2=1 := by have := Nat.odd_iff.mp odd;unfold elmDistance at dist;omega
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have ht := fern_candidate D free
  obtain ⟨_,path,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  have eight := (jade_small_mod dv (kalmia_limit side).1).2.2
  have oh := Nat.odd_iff.mp (camellia_leaf D free).2.2
  obtain ⟨span,room,deep,lim⟩ :=
    uro_room large width dist ht fail pe (by omega) ceil (oncPrior_kalmia_small side fail (by omega))
  exact uro_shift_exclude side er odd ou oh (wattle_ivy path) eight dm near
    span room deep lim tt ht z

theorem zyg_cross (ou : u%2=1) (ot : t%2=1) (cp : 0<C) (z : ℕ) :
    uroLeft z t u q≤uroRight z t u C+q := by
  have ff := vls_cross ou ot
  have le := Nat.le_mul_of_pos_right (2^t) cp
  have up : 0<2^u := by positivity
  have fp : 0<2^(t/2+(u+3)/2) := by positivity
  unfold uroLeft uroRight
  split <;> omega

#print axioms zyg_upper
#print axioms zyg_large
#print axioms zyg_cross

end FiveSeedForest
