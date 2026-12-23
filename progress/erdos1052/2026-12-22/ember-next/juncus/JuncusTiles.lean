import JuncusWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem jnc_reach (H : DorRun e d u g m t f x q a) (start : JncAt d q m a b)
    (room : b+(i+s)<a) (cx : urtX d a (b+i)=urtX d a b*2^i+c)
    (vx : rdoV q m a (b+i)=rdoV q m a b*2^i+v)
    (ok : jncWalk s i c v=true) :
    ∃ y z, urtX d a (b+(i+s))=urtX d a b*2^(i+s)+y ∧
      rdoV q m a (b+(i+s))=rdoV q m a b*2^(i+s)+z ∧ jncEnd y z := by
  induction s generalizing i c v with
  | zero =>
    rw [jncWalk,jnc_node H start (by omega) cx vx] at ok
    simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨c,v,cx,vx,ok⟩
  | succ s ih =>
    rw [jncWalk,jnc_node H start (by omega) cx vx] at ok
    simp only [Bool.not_true,Bool.false_or,List.all_eq_true] at ok
    have lo : b+i≤b+(i+1) := by omega
    have hi : b+(i+1)<a := by omega
    have lc := dor_urt_cut H lo hi
    have lv := (dor_ste_cut lo hi H).2
    rw [show b+(i+1)-(b+i)=1 by omega,pow_one] at lc lv
    have child : ∀ r k : ℕ, r/2=k → ∃ x∈[0,1], r=2*k+x := by
      intro r k rk
      by_cases even : r=2*k
      · exact ⟨0,by decide,by omega⟩
      exact ⟨1,by decide,by omega⟩
    obtain ⟨x,hx,ex⟩ := child _ _ lc
    obtain ⟨y,hy,ey⟩ := child _ _ lv
    have nextC : urtX d a (b+(i+1))=urtX d a b*2^(i+1)+(2*c+x) := by
      rw [ex,cx,pow_succ]
      ring
    have nextV : rdoV q m a (b+(i+1))=rdoV q m a b*2^(i+1)+(2*v+y) := by
      rw [ey,vx,pow_succ]
      ring
    have out := ih (by omega) nextC nextV (ok x hx y hy)
    rwa [show i+1+s=i+(s+1) by omega] at out

def JncBlock (d q m a b : ℕ) : Prop :=
  (urtX d a (b+60)=urtX d a b*2^60 ∧
    rdoV q m a (b+60)=rdoV q m a b*2^60+(2^60-1)) ∨
  (urtX d a (b+60)=urtX d a b*2^60+(2^60-1) ∧
    rdoV q m a (b+60)=rdoV q m a b*2^60)

theorem jnc_step (H : DorRun e d u g m t f x q a) (start : JncAt d q m a b)
    (room : b+61<a) : JncBlock d q m a b := by
  obtain ⟨y,z,cy,vz,out⟩ := jnc_reach (i:=0) (s:=61) (c:=0) (v:=0) H start room
    (by simp) (by simp) jnc_walk
  have le : b+60≤b+61 := by omega
  have lc := dor_urt_cut H le room
  have lv := (dor_ste_cut le room H).2
  rw [show b+61-(b+60)=1 by omega,pow_one] at lc lv
  rw [zero_add] at cy vz
  unfold jncEnd at out
  unfold JncBlock
  rcases out with out|out
  · exact Or.inl ⟨by omega,by omega⟩
  exact Or.inr ⟨by omega,by omega⟩

theorem jnc_next (H : DorRun e d u g m t f x q a) (start : JncAt d q m a b)
    (room : b+61<a) : JncAt d q m a (b+60) := by
  have step := jnc_step H start room
  obtain ⟨hd,ld,sm⟩ := start
  have rel := congrArg (fun z => z*2^60) sm
  rw [add_mul,add_mul,one_mul,←pow_add] at rel
  have low : ∀ x y z : ℕ, x+y+2^60=z → x+(y+(2^60-1))+1=z := by
    intro i j k h
    rw [Nat.add_assoc i _ 1,Nat.add_assoc j _ 1,Nat.sub_add_cancel (by decide : 1≤(2:ℕ)^60)]
    simpa only [add_assoc] using h
  have high : ∀ x y z : ℕ, x+y+2^60=z → x+(2^60-1)+y+1=z := by
    intro i j k h
    rw [Nat.add_right_comm i _ j,add_assoc,Nat.sub_add_cancel (by decide : 1≤(2:ℕ)^60)]
    exact h
  have hd' := dvd_mul_of_dvd_left hd (2^60)
  have ld' := dvd_mul_of_dvd_left ld (2^60)
  unfold JncAt
  rcases step with ⟨c,v⟩|⟨c,v⟩ <;> rw [c,v]
  · exact ⟨hd',dvd_add ld' (dvd_refl _),low _ _ _ rel⟩
  exact ⟨dvd_add hd' (dvd_refl _),ld',high _ _ _ rel⟩

theorem jnc_boundaries (H : DorRun e d u g m t f x q a)
    (room : 60*k+1<a) : JncAt d q m a (60*k) := by
  induction k with
  | zero =>
    have start := dor_urt_bound H (by omega : 0<a)
    have vc : rdoV q m a 0=0 := by omega
    have cc : urtX d a 0=0 := by simp [urtX]
    simp [JncAt,vc,cc]
  | succ k ih =>
    rw [Nat.mul_succ]
    exact jnc_next H (ih (by omega)) (by omega)

theorem jnc_blocks (H : DorRun e d u g m t f x q a)
    (room : b+61<a) (align : 60∣b) : JncBlock d q m a b := by
  obtain ⟨k,rfl⟩ := align
  exact jnc_step H (jnc_boundaries H (by omega)) room

#print axioms jnc_reach
#print axioms jnc_step
#print axioms jnc_next
#print axioms jnc_boundaries
#print axioms jnc_blocks

end FiveSeedForest
