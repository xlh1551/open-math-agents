import WattlePath

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem wattle_ivy (H : WattlePath p) : Ivy (p-1) := by
  induction H with
  | base => exact Ivy.zero
  | step link phase _ _ _ ih => exact ivy_next link phase ih

theorem wattle_unfold (H : WattlePath p) :
    ∃v x : ℕ,p+1=2^v*x ∧ v%4=1 ∧ WattlePath x := by
  cases H with
  | base => exact ⟨1,1,rfl,rfl,WattlePath.base⟩
  | step link phase _ _ child => exact ⟨_,_,link,phase,child⟩

noncomputable def wattleWords (r k : ℕ) :=
  (range (2^k)).filter fun z => ∃p : ℕ,WattlePath p ∧ p%7=r ∧ (p-1)%2^k=z

theorem wattle_mem (H : WattlePath p) (k : ℕ) :
    (p-1)%2^k∈wattleWords (p%7) k :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),p,H,rfl,rfl⟩

theorem wattle_blank (bad : ¬(1≤r ∧ r≤5)) (k : ℕ) : wattleWords r k=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨p,H,rfl,_⟩ := (mem_filter.mp hz).2
  exact bad (wattle_state H)

theorem wattle_sub (r k : ℕ) : wattleWords r k⊆ivyBase k := by
  intro z hz
  obtain ⟨p,H,_,rfl⟩ := (mem_filter.mp hz).2
  exact ivy_base (wattle_ivy H) k

def wattlePut (k v c z : ℕ) : ℕ := (2^v*z+c)%2^k

theorem wattle_put (H : WattlePath x) (state : x%7=r)
    (link : p-1=2^v*(x-1)+c) (width : k=v+w) :
    (p-1)%2^k∈(wattleWords r w).image (wattlePut k v c) := by
  subst r
  refine mem_image.mpr ⟨_,wattle_mem H w,?_⟩
  unfold wattlePut
  rw [link,width,pow_add]
  exact ((Nat.mod_modEq (x-1) (2^w)).mul_left' (2^v)).add_right c

theorem wattle_strip (H : WattlePath p) (link : p+1=2^v*x)
    (phase : v%4=1) (child : WattlePath x) (high : 13≤v) :
    ∃y : ℕ,WattlePath y ∧ y%7=p%7 ∧ p-1=2^12*(y-1)+8190 := by
  have xp : 1≤x := by have := wattle_state child;omega
  have vp : 2≤2^(v-12) := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤v-12 by omega)
  have pos : 2≤2^(v-12)*x := vp.trans (Nat.le_mul_of_pos_right _ xp)
  let y := 2^(v-12)*x-1
  have eq : y+1=2^(v-12)*x := by unfold y;omega
  have base : p+1=2^12*(y+1) := by
    rw [eq,←mul_assoc,←pow_add,show 12+(v-12)=v by omega,link]
  have md : y%7=p%7 := by omega
  have st := wattle_state H
  exact ⟨y,WattlePath.step eq (by omega) (by omega) (by omega) child,md,by omega⟩

#print axioms wattle_ivy
#print axioms wattle_unfold
#print axioms wattle_mem
#print axioms wattle_blank
#print axioms wattle_sub
#print axioms wattle_put
#print axioms wattle_strip

end FiveSeedForest
