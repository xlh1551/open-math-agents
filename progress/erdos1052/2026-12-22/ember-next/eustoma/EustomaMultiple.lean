import EustomaOffset

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem eust_residue (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) (2*bayWidth d-e) t m q)
    (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    let u := 2*bayWidth d-e
    e%6=1 ∧ q<e ∧ q ≡ 1+2^u [MOD 8] ∧ (q:ℤ) ≡ 2^u+(1-2^t*R)^2 [ZMOD e] := by
  obtain ⟨_,_,big,_,low,_⟩ := quill_facts bad
  obtain ⟨_,A⟩ := elder_data bad upper
  have off := A.below
  have scale := H.scale
  have cap : m≤Nat.log 2 e := by omega
  have small := H.top.trans_le ((Nat.pow_le_pow_right (by decide) cap).trans
    (Nat.pow_log_le_self 2 (by omega)))
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  intro u
  have oe : E%6=1 := D.residue
  have odd := Nat.odd_iff.mpr (show E%2=1 by omega)
  obtain ⟨_,_,dv⟩ := (camellia_residue D free).resolve_left fail.not_ge
  have de : d ≡ 1 [MOD E] := ((Nat.modEq_iff_dvd' free.1.le).mpr
    ((dvd_mul_left E 120).trans dv)).symm
  have side : KalmiaSide E d (bayWidth d) (bayHeight d) u q (2^u) :=
    Or.inr ⟨rfl,f,x,H.hu,H.high⟩
  exact ⟨oe,small,kalmia_eight side odd (by unfold E;omega) (jade_small_mod dv free.1.le).2.2,
    elder_residue H.high H.hu H.time odd de res⟩

theorem eust_multiple (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (ev : bayWidth d%2=0) (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    let u := 2*bayWidth d-e
    let t := (u+1)/2
    ∃ f x m q c : ℕ, EustData e d f x (bayWidth d) (bayHeight d) u t m q ∧ q<e ∧
      (2:ℤ)^u+(1-2^t*R)^2=q+(e:ℤ)*c ∧ 8∣c ∧ (c%3=0 ∨ c%3=1) ∧ 16≤c := by
  intro u t
  obtain ⟨f,x,m,q,H,side⟩ := eust_data bad upper res
  obtain ⟨oe,small,eight,md⟩ := eust_residue bad upper H res
  let T := ((1:ℤ)-2^t*R).natAbs
  have cast : ((2^u+T^2:ℕ):ℤ)=2^u+(1-2^t*R)^2 := by
    unfold T
    push_cast
    rw [sq_abs]
  have hit : q ≡ 2^u+T^2 [MOD e] := Int.natCast_modEq_iff.mp (by rw [cast];exact md)
  have large : e≤2^u+T^2 := by
    have le := side.resolve_right (eust_even H ev)
    rw [←cast] at le
    exact_mod_cast le
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' (small.le.trans large)).mp hit
  have line : 2^u+T^2=q+e*c := by omega
  have time := H.time
  have dv : 2∣2^t*R.natAbs := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 1≤t by omega)) _
  have az : ((2:ℤ)^t*R).natAbs=2^t*R.natAbs := by simp [Int.natAbs_mul,Int.natAbs_pow]
  have ot : Odd T := Nat.odd_iff.mpr (by unfold T;omega)
  have cp : 0<c := by by_contra! z;rw [show c=0 by omega,mul_zero] at line;omega
  refine ⟨f,x,m,q,c,H,small,?_,eust_offset oe ot eight (eust_three H ev) line cp⟩
  rw [←cast,line];push_cast;rfl

#print axioms eust_residue
#print axioms eust_multiple

end FiveSeedForest
