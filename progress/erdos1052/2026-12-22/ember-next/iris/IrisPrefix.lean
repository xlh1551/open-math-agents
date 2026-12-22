import IrisTail

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem iris_prefix (F : NettleForest) (mm : m∈F.nodes)
    (least : ∀x∈F.nodes,m≤x) (single : ∀x∈F.leaves,x=m)
    (prime : ∀x∈F.nodes,Nat.Prime x)
    (odd : Odd e) (dv : F.value∣2^e+1) (lo : 2*F.width≤e)
    (phase : F.cost m%12=5) :
    4096*(2^F.width-F.value)≤7697*2^(F.width-F.cost m) := by
  by_contra! bad
  have root : F.value%5=1 := by
    have := (camellia_mod (wattle_path F prime mm single (nettle_value_large F mm least) odd dv)).1
    omega
  obtain ⟨dm,path⟩ := nettle_path F mm single (nettle_value_large F mm least)
  obtain ⟨res,_⟩ := fern_path F path dm odd dv
  obtain ⟨u,split⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨q,H⟩ := peony_lower F mm least dv split
  have hj := H.ha
  have lt := H.below
  have tight := fern_strict H.high hj lt res (sage_single F mm least single)
  rw [pow_succ'] at tight
  have leaf := (nettle_leaf F (nettle_least F mm least)).1
  have pow : 2^(F.width-F.cost m)*(m+1)=2^F.width := by
    rw [leaf,←pow_add,Nat.sub_add_cancel hj]
  rw [mul_add,mul_one] at pow
  let L := 2^F.width-F.value-2^(F.width-F.cost m)
  have eq : F.value+L=2^(F.width-F.cost m)*m := by unfold L;omega
  obtain ⟨z,b,T,zm,ze,zp,ts,shift,rem⟩ :=
    gardenia_parent F mm single path mm eq (by unfold L;omega) (by unfold L;omega)
  obtain ⟨y,c,U,ym,ye,yp,us,shift',rem'⟩ :=
    gardenia_parent F mm single path zm zp ts (by unfold L at rem;omega)
  obtain ⟨x,f,V,xm,xe,xp,vs,shift'',rem''⟩ :=
    gardenia_parent F mm single path ym yp us (by unfold L at rem;omega)
  have cap := iris_tail F mm single path prime root xm xp vs (by omega) phase
  unfold L at rem
  omega

#print axioms iris_prefix

end FiveSeedForest
