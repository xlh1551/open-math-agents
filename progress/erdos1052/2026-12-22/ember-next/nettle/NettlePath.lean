import NettleMulti

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem nettle_path (F : NettleForest) (mm : m∈F.nodes)
    (single : ∀p∈F.leaves,p=m) (big : 1<F.value) :
    F.value∈F.nodes ∧ ∀p∈F.nodes,(F.kids p).card≤1 := by
  have pos : 0<F.roots.card := by
    by_contra! no
    have nil := card_eq_zero.mp (Nat.eq_zero_of_le_zero no)
    simp [NettleForest.value,nil] at big
  let t := fun p => (F.kids p).card + if p=m then 1 else 0
  have lo : ∀p∈F.nodes,1≤t p := by
    intro p pm
    by_cases eq : p=m
    · simp [t,eq]
    have np : (F.kids p).card≠0 := fun h =>
      eq (single p (mem_filter.mpr ⟨pm,card_eq_zero.mp h⟩))
    simp only [t,if_neg eq]
    omega
  have total : F.roots.card+(∑p∈F.nodes,t p)=F.nodes.card+1 := by
    simp only [t,sum_add_distrib,sum_ite_eq',if_pos mm,←add_assoc,nettle_count]
  have bd : (∑_p∈F.nodes,1)≤∑p∈F.nodes,t p := sum_le_sum lo
  simp at bd
  have eq : F.roots.card=1 := by omega
  obtain ⟨x,hx⟩ := card_eq_one.mp eq
  constructor
  · have mem : x∈F.roots := by simp [hx]
    simpa only [NettleForest.value,hx,prod_singleton] using (mem_sdiff.mp mem).1
  intro p pm
  by_contra! high
  have strict : (∑_p∈F.nodes,1)<∑p∈F.nodes,t p :=
    sum_lt_sum lo ⟨p,pm,by unfold t;omega⟩
  simp at strict
  omega

theorem nettle_step (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (pm : p∈F.nodes) : ∃v x : ℕ,p+1=2^v*x ∧ x<p ∧ (x=1 ∨ x∈F.nodes) := by
  have eq := F.expand p pm
  rcases Nat.eq_zero_or_pos (F.kids p).card with zero|pos
  · rw [card_eq_zero.mp zero,prod_empty] at eq
    exact ⟨_,1,eq,F.large p pm,Or.inl rfl⟩
  obtain ⟨x,hx⟩ := card_eq_one.mp (le_antisymm (path p pm) pos)
  have xm : x∈F.kids p := by simp [hx]
  rw [hx,prod_singleton] at eq
  exact ⟨_,x,eq,nettle_decrease F pm xm,Or.inr (F.inside p pm xm)⟩

theorem nettle_drop (eq : p=2^w*b+r) (lt : r+1<2^w) (step : p+1=2^v*x) :
    v<w ∧ ∃y : ℕ,r+1=2^v*y ∧ x=2^(w-v)*b+y ∧ y<2^(w-v) := by
  have sum : 2^w*b+(r+1)=2^v*x := by omega
  have vw : v<w := by
    by_contra! hv
    have dv : 2^w∣2^w*b+(r+1) := by rw [sum];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hv) x
    have dd : 2^w∣r+1 := (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr dv
    exact lt.not_ge (Nat.le_of_dvd (Nat.succ_pos r) dd)
  have dv : 2^v∣2^w*b+(r+1) := by rw [sum];exact dvd_mul_right _ _
  obtain ⟨y,hy⟩ := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 vw.le) b)).mpr dv
  have exp : 2^v*2^(w-v)=2^w := by rw [←pow_add,Nat.add_sub_of_le vw.le]
  refine ⟨vw,y,hy,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0<2^v by positivity)
    rw [mul_add,←mul_assoc,exp,←hy,sum]
  exact Nat.lt_of_mul_lt_mul_left (show 2^v*y<2^v*2^(w-v) by rwa [←hy,exp])

theorem nettle_prefix (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (pm : p∈F.nodes) (eq : p=2^w*b+r) (pos : 0<r) (half : 2*r≤2^w) :
    3∣b := by
  induction p using Nat.strong_induction_on generalizing w r with
  | h p ih =>
    by_cases one : r=1
    · have mod := F.residue p pm
      apply ((show Nat.Coprime 3 2 by decide).pow_right w).dvd_of_dvd_mul_left
      omega
    have ww : 2≤w := by
      by_contra! low
      have := Nat.pow_le_pow_right (by decide : 0<2) (show w≤1 by omega)
      omega
    have even : 4∣2^w := pow_dvd_pow 2 ww
    have odd := nettle_odd F pm
    have two : 2∣2^w*b := dvd_mul_of_dvd_left (dvd_trans (by decide : 2∣4) even) _
    have strict : 2*(r+1)≤2^w := by omega
    obtain ⟨v,x,step,less,mem⟩ := nettle_step F path pm
    obtain ⟨vw,y,mul,link,_⟩ := nettle_drop eq (by omega) step
    have yp : 0<y := by by_contra! le;rw [show y=0 by omega,mul_zero] at mul;omega
    rcases mem with one'|xm
    · by_cases z : b=0
      · rw [z];exact dvd_zero _
      have := Nat.mul_pos (show 0<2^(w-v) by positivity) (show 0<b by omega)
      omega
    apply ih x less xm link yp
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^v by positivity)
    rw [mul_left_comm,←mul,←pow_add,Nat.add_sub_of_le vw.le]
    exact strict

theorem nettle_bound (F : NettleForest) (path : ∀p∈F.nodes,(F.kids p).card≤1)
    (dm : d∈F.nodes) (eq : d+2^(c-a)*f=2*2^c+q) (lt : a<c) (div : 3∣f) (pos : 0<q) (big : q≤d) :
    2^(c-a)<2*q := by
  have id : 2^(c-a)*2^(a+1)=2*2^c := by
    rw [←pow_add,show c-a+(a+1)=c+1 by omega,pow_succ']
  have le : f≤2^(a+1) := Nat.le_of_mul_le_mul_left (by omega) (show 0<2^(c-a) by positivity)
  have link : d=2^(c-a)*(2^(a+1)-f)+q := by rw [Nat.mul_sub];omega
  by_contra! ge
  have hit := nettle_prefix F path dm link pos ge
  have dv : 3∣2^(a+1) := by simpa only [Nat.sub_add_cancel le] using Nat.dvd_add hit div
  exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow dv)

#print axioms nettle_path
#print axioms nettle_step
#print axioms nettle_drop
#print axioms nettle_prefix
#print axioms nettle_bound

end FiveSeedForest
