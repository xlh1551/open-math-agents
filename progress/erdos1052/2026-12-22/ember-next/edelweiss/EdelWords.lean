import EdelPath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def edelWords (r k : ℕ) :=
  (range (2^k)).filter fun z => ∃p : ℕ,EdelPath p ∧ (p+1)%1001=r ∧ (p-1)%2^k=z

theorem edel_mem (H : EdelPath p) (k : ℕ) :
    (p-1)%2^k∈edelWords ((p+1)%1001) k :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),p,H,rfl,rfl⟩

theorem edel_blank (bad : ¬EdelUnit r) (k : ℕ) : edelWords r k=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨p,H,rfl,_⟩ := (mem_filter.mp hz).2
  exact bad (edel_state H)

theorem edel_put (H : EdelPath x) (state : (x+1)%1001=r)
    (link : p-1=2^v*(x-1)+c) (width : k=v+w) :
    (p-1)%2^k∈(edelWords r w).image (wattlePut k v c) := by
  subst r
  refine mem_image.mpr ⟨_,edel_mem H w,?_⟩
  unfold wattlePut
  rw [link,width,pow_add]
  exact ((Nat.mod_modEq (x-1) (2^w)).mul_left' (2^v)).add_right c

theorem edel_strip (link : p+1=2^v*x) (phase : v%4=1)
    (unit : EdelUnit x) (child : EdelPath x) (high : 5≤v) :
    ∃y : ℕ,EdelPath y ∧ (y+1)%1001=edelG ((p+1)%1001) ∧ p-1=2^4*(y-1)+30 := by
  have xp : 1≤x := by have := unit.1;omega
  have vp : 2≤2^(v-4) := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤v-4 by omega)
  have pos : 2≤2^(v-4)*x := vp.trans (Nat.le_mul_of_pos_right _ xp)
  let y := 2^(v-4)*x-1
  have eq : y+1=2^(v-4)*x := by unfold y;omega
  have base : p+1=2^4*(y+1) := by
    rw [eq,←mul_assoc,←pow_add,show 4+(v-4)=v by omega,link]
  have md : (y+1)%1001=edelG ((p+1)%1001) := by
    unfold edelG
    rw [Nat.mul_mod_mod,base,←mul_assoc]
    have hit := (show 438*2^4 ≡ 1 [MOD 1001] by decide).mul_right (y+1)
    rw [one_mul] at hit
    exact hit.symm
  exact ⟨y,EdelPath.step eq (by omega) unit child,md,by omega⟩

#print axioms edel_mem
#print axioms edel_blank
#print axioms edel_put
#print axioms edel_strip

end FiveSeedForest
