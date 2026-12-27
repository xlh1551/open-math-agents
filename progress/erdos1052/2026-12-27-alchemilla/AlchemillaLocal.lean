import AlchemillaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {E U V A B X Y p : ℕ}

structure AlcRep (E U V : ℕ) : Prop where
  up : 0<U
  vp : 0<V
  co : U.Coprime V
  norm : U^2+U*V+V^2=E

theorem alc_zero (rep : AlcRep E U V) (dv : p∣E) :
    (U:ZMod p)^2+(U:ZMod p)*V+(V:ZMod p)^2=0 := by
  rw [←rep.norm] at dv
  have hit := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at hit
  exact hit

theorem alc_vnz [Fact p.Prime] (rep : AlcRep E U V) (dv : p∣E) :
    (V:ZMod p)≠0 := by
  have pp : p.Prime := Fact.out
  have eq := alc_zero rep dv
  intro z
  have usq : (U:ZMod p)^2=0 := by simpa [z] using eq
  have ud := (ZMod.natCast_eq_zero_iff _ _).mp (sq_eq_zero_iff.mp usq)
  have vd := (ZMod.natCast_eq_zero_iff _ _).mp z
  have := Nat.eq_one_of_dvd_coprimes rep.co ud vd
  exact pp.ne_one this

theorem alc_root [Fact p.Prime] (rep : AlcRep E U V) (dv : p∣E) :
    ((U:ZMod p)/V)^2+(U:ZMod p)/V+1=0 := by
  have nv := alc_vnz rep dv
  have eq := alc_zero rep dv
  field_simp
  linear_combination eq

-- Relative to any fixed root, all the other roots coincide.
theorem alc_roots {K : Type*} [Field K] {a b c : K}
    (ra : a^2+a+1=0) (rb : b^2+b+1=0) (rc : c^2+c+1=0)
    (same : a=c ↔ b=c) : a=b := by
  by_cases ac : a=c
  · exact ac.trans (same.mp ac).symm
  have bc : b≠c := fun eq => ac (same.mpr eq)
  have one : (a-c)*(a+c+1)=0 := by linear_combination ra-rc
  have two : (b-c)*(b+c+1)=0 := by linear_combination rb-rc
  have e := (mul_eq_zero.mp one).resolve_left (sub_ne_zero.mpr ac)
  have f := (mul_eq_zero.mp two).resolve_left (sub_ne_zero.mpr bc)
  linear_combination e-f

theorem alc_ratio [Fact p.Prime] (rep : AlcRep E U V) (other : AlcRep E A B)
    (dv : p∣E) :
    (U:ZMod p)/V=(A:ZMod p)/B ↔ U*B ≡ A*V [MOD p] := by
  rw [div_eq_div_iff (alc_vnz rep dv) (alc_vnz other dv),
    ←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul]

theorem alc_local (rep : AlcRep E U V) (other : AlcRep E A B)
    (base : AlcRep E X Y) (pp : p.Prime) (dv : p∣E)
    (same : U*Y ≡ X*V [MOD p] ↔ A*Y ≡ X*B [MOD p]) :
    U*B ≡ A*V [MOD p] := by
  let : Fact p.Prime := ⟨pp⟩
  apply (alc_ratio rep other dv).mp
  apply alc_roots (alc_root rep dv) (alc_root other dv) (alc_root base dv)
  rwa [alc_ratio rep base dv,alc_ratio other base dv]

#print axioms alc_zero
#print axioms alc_vnz
#print axioms alc_root
#print axioms alc_roots
#print axioms alc_ratio
#print axioms alc_local

end FiveSeedForest
