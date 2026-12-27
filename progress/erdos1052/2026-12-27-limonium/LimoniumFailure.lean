import LimoniumLower
import LimoniumUpper
import LimoniumLevel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lmn_cap (eq : u=23+2*i) (bound : (15*c)^2≤2^(u-12)) : c<2^(i+2) := by
  by_contra! no
  have cmp := (Nat.pow_le_pow_left (Nat.mul_le_mul_left 15 no) 2).trans bound
  have stop : 3600*2^(i*2)≤2048*2^(i*2) := by
    calc
      _ = (15*2^(i+2))^2 := by rw [pow_add (2:ℕ) i 2,pow_mul];ring
      _ ≤ 2^(u-12) := cmp
      _ = _ := by rw [show u-12=11+i*2 by omega,pow_add,show (2:ℕ)^11=2048 by decide]
  have : 0<(2:ℕ)^(i*2) := by positivity
  omega

theorem lmn_row_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (eq : elmDistance (padicValNat 2 n) (2*bayWidth d)=23+2*i)
    (le : elmDistance (padicValNat 2 n) (2*bayWidth d)≤R) (good : p%2^R∉lmnTiny R) :
    let u := elmDistance (padicValNat 2 n) (2*bayWidth d)
    p%2^R∈lmnRow R u (i+2) ((d-1)%2^u) := by
  intro u
  obtain ⟨dp,_,dv⟩ := (camellia_residue D free).resolve_left bad.not_ge
  have dd := (Nat.mod_modEq (d-1) (2^u)).add_right 1
  rw [Nat.sub_add_cancel dp.one_le] at dd
  have res : padicValNat 2 n%6=1 := D.residue
  have op := pp.odd_of_ne_two (by intro e;rw [e] at fac;omega)
  have rp : p%2^R ≡ p [MOD 2^u] := (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 le)
  have odd : Odd (p%2^R) := by
    apply Nat.odd_iff.mpr
    exact (show p%2^R%2=p%2 from rp.of_dvd
      (pow_dvd_pow 2 (show 1≤u by unfold u;omega))).trans (Nat.odd_iff.mp op)
  have lt : p%2^R∈range (2^R) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  unfold lmnRow
  rcases lt_or_ge (padicValNat 2 n) (2*bayWidth d) with upper|lower
  · obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
    have lo : 27≤elmDistance (padicValNat 2 n) (2*bayWidth d) := by
      have := ist_square_failure D free pp fac bad
      unfold elmDistance
      omega
    obtain ⟨c,pos,cap,hit⟩ := lmn_upper H pp op fac dv lo (hls_distance D free bad upper) bad dd rp
    exact mem_union_right _ (mem_union_right _
      (mem_filter.mpr ⟨lt,odd,c,pos,lmn_cap eq cap,hit⟩))
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  obtain ⟨v,m,q,H⟩ := ist_record fail lower
  have sp := H.lower.split
  have same : v=elmDistance (padicValNat 2 n) (2*bayWidth d) := by unfold elmDistance;omega
  rw [same] at H
  obtain ⟨c,pos,cap,hit⟩ := lmn_lower fail pp fac H le good dd rp
  rcases hit with poshit|neghit
  · exact mem_union_left _ (mem_filter.mpr ⟨lt,odd,c,pos,lmn_cap eq cap,poshit⟩)
  exact mem_union_right _ (mem_union_left _
    (mem_filter.mpr ⟨lt,odd,c,pos,lmn_cap eq cap,neghit⟩))

theorem lmn_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (le : elmDistance (padicValNat 2 n) (2*bayWidth d)≤R) (good : p%2^R∉lmnTiny R) :
    ∃ i : ℕ, elmDistance (padicValNat 2 n) (2*bayWidth d)=23+2*i ∧ p%2^R∈lmnLevel R i := by
  obtain ⟨_,_,_,_,eight,legal,odd,_⟩ := dill_data D free bad
  have lo : 23≤elmDistance (padicValNat 2 n) (2*bayWidth d) := by
    have := ist_square_failure D free pp fac bad
    unfold elmDistance
    omega
  obtain ⟨i,eq⟩ : ∃ i : ℕ, elmDistance (padicValNat 2 n) (2*bayWidth d)=23+2*i :=
    ⟨(elmDistance (padicValNat 2 n) (2*bayWidth d)-23)/2,by omega⟩
  exact ⟨i,eq,lmn_level_mem eq le legal eight (lmn_row_failure D free pp fac bad eq le good)⟩

#print axioms lmn_cap
#print axioms lmn_row_failure
#print axioms lmn_failure

end FiveSeedForest
