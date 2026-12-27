import UrospermumCodes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D F K L M P R T X Y a b c d e f h i j k n o p q r s u v w x y : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem uro_clip (clip : v=min u (2*R)) (r : ℕ) :
    2^v ≡ 2^u [MOD 2^R] ∧ 2^(r/2+(v+3)/2) ≡ 2^(r/2+(u+3)/2) [MOD 2^R] := by
  by_cases short : u≤2*R
  · rw [clip,min_eq_left short]
    exact ⟨Nat.ModEq.refl _,Nat.ModEq.refl _⟩
  have zero (k : ℕ) (le : R≤k) : 2^k ≡ 0 [MOD 2^R] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 le)
  rw [clip,min_eq_right (by omega : 2*R≤u)]
  exact ⟨(zero (2*R) (by omega)).trans (zero u (by omega)).symm,
    (zero (r/2+(2*R+3)/2) (by omega)).trans (zero (r/2+(u+3)/2) (by omega)).symm⟩

theorem uro_decode (side : KalmiaSide e d j h u q C) (width : R≤j)
    (dd : D ≡ d [MOD 2^R]) (uv : 2^v ≡ 2^u [MOD 2^R]) :
    ∃ i : ℕ, i<2 ∧ uroC i v ≡ C [MOD 2^R] ∧ uroL i v D ≡ D*q [MOD 2^R] := by
  have dv : (2:ℕ)^R∣2^j := pow_dvd_pow 2 width
  rcases side with ⟨rfl,low⟩|⟨rfl,f,a,rfl,high⟩
  · refine ⟨0,by decide,Nat.ModEq.refl _,?_⟩
    exact ((uv.mul (dd.pow 2)).add_right 1).trans
      ((low.main.of_dvd dv).trans (dd.mul_right q).symm)
  exact ⟨1,by decide,uv,((dd.pow 2).add uv).trans
    ((high.main.of_dvd dv).trans (dd.mul_right q).symm)⟩

theorem uro_rebuild (side : KalmiaSide e d j h u q C) (width : R≤j)
    (dd : D ≡ d [MOD 2^R]) (clip : v=min u (2*R)) (r s : ℕ) :
    ∃ i : ℕ, i<2 ∧ uroX i s r v D ≡ D*uroLeft s r u q [MOD 2^R] ∧
      uroY i s r v D ≡ D*uroRight s r u C [MOD 2^R] := by
  obtain ⟨uv,ff⟩ := uro_clip clip r
  obtain ⟨i,hi,cc,ll⟩ := uro_decode side width dd uv
  have aa := (uv.add_left 1).add (cc.mul_left (2^r))
  refine ⟨i,hi,?_⟩
  unfold uroX uroLeft uroY uroRight
  split
  · rw [mul_add D _ q]
    exact ⟨(ff.mul_left D).add ll,aa.mul_left D⟩
  exact ⟨ll,(aa.add ff).mul_left D⟩

theorem uro_fiber (base : 1≤R) (op : Odd p) (xp : X ≡ d*x [MOD 2^R])
    (yp : Y ≡ d*y [MOD 2^R]) (cp : 0<c) (small : c<2^(K+3)) (eq : x+p*c=y) :
    p%2^R∈lmnFiber R R (K+3) X d Y := by
  have rp := Nat.mod_modEq p (2^R)
  have odd : Odd (p%2^R) := Nat.odd_iff.mpr
    ((show (p%2^R)%2=p%2 from rp.of_dvd (pow_dvd_pow 2 base)).trans (Nat.odd_iff.mp op))
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),odd,c,cp,small,?_⟩
  apply (xp.add ((rp.mul_right c).mul_left d)).trans
  rw [←mul_add,eq]
  exact yp.symm

theorem uro_result (base : 1≤R) (op : Odd p) (fac : e=p*r)
    (xp : X ≡ d*x [MOD 2^R]) (yp : Y ≡ d*y [MOD 2^R]) (hit : UroSigned K p x y) :
    ∃ o : ℕ, o<2 ∧ e%2^R∈uroResult R K r o d X Y := by
  have same : (p%2^R*r)%2^R=e%2^R := by
    rw [fac]
    exact (Nat.mod_modEq p (2^R)).mul_right r
  obtain ⟨c,cp,small,eq|eq⟩ := hit
  · exact ⟨0,by decide,mem_image.mpr ⟨_,uro_fiber base op xp yp cp small eq,same⟩⟩
  exact ⟨1,by decide,mem_image.mpr ⟨_,uro_fiber base op yp xp cp small eq,same⟩⟩

#print axioms uro_clip
#print axioms uro_decode
#print axioms uro_rebuild
#print axioms uro_fiber
#print axioms uro_result

end FiveSeedForest
