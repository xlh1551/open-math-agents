import TagetesBase
import TagetesDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {T H d e g h j k m p r : ℕ} {J W L s : ℤ}

theorem tgt_eighth (jp : 0<J) (wj : 2*J≤W) (hp : 0<h) (val : s.natAbs=2^h)
    (eq : sldForm (8*d) s J W L=0) :
    ∃ (k : ℕ) (z : ℤ), h=8*k ∧ z.natAbs=2^k ∧ sldForm d z J W L=0 := by
  rw [show 8*d=2*(2*(2*d)) by ring] at eq
  obtain ⟨a,x,ha,hx,ex⟩ := tgt_halve jp wj hp val eq
  obtain ⟨b,y,hb,hy,ey⟩ := tgt_halve jp wj (by omega) hx ex
  obtain ⟨c,z,hc,hz,ez⟩ := tgt_halve jp wj (by omega) hy ey
  exact ⟨c,z,by omega,hz,ez⟩

theorem tgt_eight (hp : 0<h) (val : s.natAbs=2^h) (big : 2≤H) :
    sldForm 8 s 2 (2*(H:ℤ)) L≠0 := by
  intro eq
  obtain ⟨k,z,hk,hz,ez⟩ := tgt_eighth (d:=1) (by decide : (0:ℤ)<2)
    (by omega : (2:ℤ)*2≤2*(H:ℤ)) hp val eq
  have dv : (2:ℤ)∣z :=
    Int.natAbs_dvd_natAbs.mp (by rw [hz];exact pow_dvd_pow 2 (show 1≤k by omega))
  obtain ⟨u,hu⟩ := dv
  rw [hu] at ez
  simp only [sldForm,sldSeq,pow_one] at ez
  ring_nf at ez
  omega

theorem tgt_sixteen (hp : 0<h) (ex : h≠16) (val : s.natAbs=2^h) (big : 2≤H) :
    sldForm 16 s 4 (4*(H:ℤ)) L≠0 := by
  intro eq
  have jp : (0:ℤ)<4 := by decide
  have wj : (2:ℤ)*4≤4*(H:ℤ) := by omega
  obtain ⟨a,x,ha,hx,ax⟩ := tgt_eighth (d:=2) jp wj hp val eq
  obtain ⟨k,z,hk,hz,ez⟩ := tgt_halve (d:=1) jp wj (by omega) hx ax
  have dv : (4:ℤ)∣z :=
    Int.natAbs_dvd_natAbs.mp (by rw [hz];exact pow_dvd_pow 2 (show 2≤k by omega))
  obtain ⟨u,hu⟩ := dv
  rw [hu] at ez
  simp only [sldForm,sldSeq,pow_one] at ez
  ring_nf at ez
  omega

theorem tgt_twentyfour (hp : 8<h) (val : s.natAbs=2^h) (big : 2≤H) :
    sldForm 24 s 6 (6*(H:ℤ)) L≠0 := by
  intro eq
  obtain ⟨k,z,hk,hz,ez⟩ := tgt_eighth (d:=3) (by decide : (0:ℤ)<6)
    (by omega : (2:ℤ)*6≤6*(H:ℤ)) (by omega) val eq
  have dv : (4:ℤ)∣z :=
    Int.natAbs_dvd_natAbs.mp (by rw [hz];exact pow_dvd_pow 2 (show 2≤k by omega))
  obtain ⟨u,hu⟩ := dv
  rw [hu] at ez
  simp only [sldForm,sldSeq] at ez
  ring_nf at ez
  omega

theorem tgt_odd_j (oj : Odd k) (dv : 2∣s.natAbs) (W L : ℤ) :
    sldForm m s k W L≠0 := by
  have kn : (k:ZMod 2)≠0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    have := Nat.odd_iff.mp oj
    omega
  have sn : (s:ZMod 2)=0 :=
    (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mpr (Int.natAbs_dvd_natAbs.mp dv)
  intro eq
  have cast := congrArg (fun x : ℤ => (x:ZMod 2)) eq
  change (sldForm m s k W L:ZMod 2)=0 at cast
  unfold sldForm at cast
  push_cast at cast
  rw [sn,zero_mul,sub_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] at cast
  exact pow_ne_zero m kn cast

theorem tgt_lower (fac : e=p*r) (res : e%6=1) (gap : r=m*p+g)
    (ml : 4≤m) (em : Even m) (rows : ¬8∣m ∨ m=8 ∨ m=16 ∨ m=24)
    (gp : 0<g) (tt : T=2^((m+g-1)/2)) (big : 2≤H) (L : ℤ) :
    sldForm m (tgtSign j T) (tgtK m) (tgtK m*H:ℕ) L≠0 := by
  have val := (tgt_abs j T).trans tt
  rcases rows with ng|rfl|rfl|rfl
  · have ok : Odd (tgtK m) := by
      have := Nat.even_iff.mp em
      unfold tgtK
      apply Nat.odd_iff.mpr
      split <;> omega
    exact tgt_odd_j ok (by rw [val];exact pow_dvd_pow 2 (show 1≤(m+g-1)/2 by omega)) _ _
  · rw [show tgtK 8=2 by decide]
    push_cast
    exact tgt_eight (by omega) val big
  · have mul : (p%6)*(r%6)%6=1 := by rwa [fac,Nat.mul_mod] at res
    have tab : ∀ a<6,∀ b<6,a*b%6=1 → a=b ∧ (a=1 ∨ a=5) := by decide +kernel
    have := tab _ (Nat.mod_lt p (by decide : 0<6)) _ (Nat.mod_lt r (by decide : 0<6)) mul
    have ex : (16+g-1)/2≠16 := by omega
    rw [show tgtK 16=4 by decide]
    push_cast
    exact tgt_sixteen (by omega) ex val big
  rw [show tgtK 24=6 by decide]
  push_cast
  exact tgt_twentyfour (by omega) val big

#print axioms tgt_eighth
#print axioms tgt_eight
#print axioms tgt_sixteen
#print axioms tgt_twentyfour
#print axioms tgt_odd_j
#print axioms tgt_lower

end FiveSeedForest
