import FoxgloveGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem fox_offset (H : EustData e d f x j h u t m q)
    (oe : e%6=1) (sm : q<e) (eight : q ≡ 1+2^u [MOD 8])
    (md : (q:ℤ) ≡ 2^u+(1-2^t*R)^2 [ZMOD e]) :
    (q:ℤ)=2^u+(1-2^t*R)^2 ∨ (8:ℤ)*e<2^u+(1-2^t*R)^2 := by
  let T := ((1:ℤ)-2^t*R).natAbs
  have cast : ((2^u+T^2:ℕ):ℤ)=2^u+(1-2^t*R)^2 := by
    unfold T
    push_cast
    rw [sq_abs]
  have hit : q ≡ 2^u+T^2 [MOD e] := Int.natCast_modEq_iff.mp (by rw [cast];exact md)
  have time := H.time
  have dv : 2∣2^t*R.natAbs := dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 1≤t by omega)) _
  have az : ((2:ℤ)^t*R).natAbs=2^t*R.natAbs := by simp [Int.natAbs_mul,Int.natAbs_pow]
  have ot : Odd T := Nat.odd_iff.mpr (by unfold T;omega)
  have cop : Nat.Coprime 8 e := by
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (show e%2=1 by omega))).symm.pow_left 3
  have cmp : q ≡ 2^u+T^2 [MOD 8] := by
    rw [add_comm _ (T^2)]
    exact eight.trans ((show T^2 ≡ 1 [MOD 8] from nerine_eight ot).symm.add_right _)
  have dvd := cop.mul_dvd_of_dvd_of_dvd cmp.dvd' hit.dvd'
  have le := hit.le_of_lt_add (sm.trans_le (Nat.le_add_left _ _))
  rw [←cast]
  rcases le.eq_or_lt with eq|lt
  · exact Or.inl (by rw [eq])
  have val := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dvd
  have pos := H.high.oq
  right
  exact_mod_cast (by omega : 8*e<2^u+T^2)

theorem fox_alternative (bad : PoppyBad e d) (upper : e<2*bayWidth d)
    (res : (2:ℤ)^(e/2) ≡ R [ZMOD e]) :
    let j := bayWidth d
    let u := 2*j-e
    let g := e+4-4*bayHeight d
    let t := (u+1)/2
    (8:ℤ)*e<2^u+(1-2^t*R)^2 ∨
      (j%2=1 ∧ 3*u+2≤g ∧ (6:ℤ)*2^u<11*R^2 ∧ (2:ℤ)^g<128*R^6) := by
  intro j u g t
  obtain ⟨f,x,m,q,H,_⟩ := eust_data bad upper res
  obtain ⟨oe,sm,eight,md⟩ := eust_residue bad upper H res
  rcases fox_offset H oe sm eight md with eq|large
  · right
    have ne : j%2≠0 := fun ev => eust_even H ev eq
    obtain ⟨_,A⟩ := elder_data bad upper
    have big := (elder_upper bad upper res).1
    have sc := H.scale
    have om : m%2=1 := by unfold j at ne;omega
    obtain ⟨band,scale⟩ := fox_band bad upper H
    have lo := fox_lower H A.wide big eq
    obtain ⟨mm,mid⟩ := fox_middle H band om lo
    have ht := H.time
    have sp := H.high.split
    have hu := H.hu
    have base := elder_lower H.high H.hu (g:=g) (by unfold g;dsimp only [u,j] at *;omega)
    exact ⟨by omega,by unfold u g j;omega,fox_growth ht big eq mid base⟩
  exact Or.inl large

#print axioms fox_offset
#print axioms fox_alternative

end FiveSeedForest
