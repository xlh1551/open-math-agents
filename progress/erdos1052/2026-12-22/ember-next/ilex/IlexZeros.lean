import IlexWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ile_offset (dv : 60∣b) (cyc : 2^60 ≡ 1 [MOD p]) :
    p∣(2^b-1)*2^i := by
  have hh := wei_reduce cyc (Nat.mod_eq_zero_of_dvd dv).symm
  rw [pow_zero] at hh
  exact dvd_mul_of_dvd_left hh.symm.dvd' _

theorem ile_node (H : DorRun e d u g m t f x q a) (deep : b+i<a) (dv : 60∣b)
    (eq : rdoV q m a (b+i)=(2^b-1)*2^i+v) : ileNode i (urtX d a (b+i)) v=true := by
  obtain ⟨lo,hi,_⟩ := dor_urt_bound H deep
  have rel : (2^b-1)*2^i+2^i=2^(b+i) := by
    rw [pow_add,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity) : 1≤(2:ℕ)^b)]
  have phase : 15∣(2^b-1)*2^i := ile_offset dv (by decide)
  obtain ⟨ld,rd⟩ := dor_ste_digits H deep
  rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd phase,zero_add,Nat.mod_mod] at rd
  have small : ∀ p, p.Prime → p≠2 → p≤41 → 2^60 ≡ 1 [MOD p] → p∣steBase d u a t →
      ¬p∣v+1 := by
    intro p pr oddp sp cyc base hit
    apply dor_ste_avoid H deep pr oddp sp base
    rw [eq,add_assoc]
    exact dvd_add (ile_offset dv cyc) hit
  have no11 := small 11 (by decide) (by decide) (by decide) (by decide) (dor_ste_one H).2.2
  have no13 := small 13 (by decide) (by decide) (by decide) (by decide) (dor_vac_thirteen H)
  simp only [ileNode,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq,←Nat.dvd_iff_mod_eq_zero]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega,by omega⟩,ld⟩,rd⟩,no11⟩,no13⟩,
    ile_upper H deep (by decide) (by decide) (by decide) (by decide)⟩,
    ile_upper H deep (by decide) (by decide) (by decide) (by decide)⟩,
    ile_upper H deep (by decide) (by decide) (by decide) (by decide)⟩,
    ile_upper H deep (by decide) (by decide) (by decide) (by decide)⟩

theorem ile_reach (H : DorRun e d u g m t f x q a) (dv : 60∣b)
    (room : b+(i+s)<a) (eq : rdoV q m a (b+i)=(2^b-1)*2^i+v)
    (ok : ileWalk s i (urtX d a (b+i)) v=true) :
    rdoV q m a (b+(i+s))≤(2^b-1)*2^(i+s)+1 := by
  induction s generalizing i v with
  | zero =>
    rw [ileWalk,ile_node H (by omega) dv eq] at ok
    simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
    rw [Nat.add_zero,eq]
    omega
  | succ s ih =>
    rw [ileWalk,ile_node H (by omega) dv eq] at ok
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
    have next : rdoV q m a (b+(i+1))=(2^b-1)*2^(i+1)+(2*v+y) := by
      rw [ey,eq,pow_succ]
      ring
    have go := ok x hx y hy
    rw [←ex] at go
    have out := ih (by omega) next go
    rwa [show i+1+s=i+(s+1) by omega] at out

theorem ile_zeros (H : DorRun e d u g m t f x q a) :
    ∃ b, 0<b ∧ b+528<a ∧ 60∣b ∧ 132910002225*b<2*a ∧ rdoU d a (b-1)=2^(b-1)-1 ∧
      rdoV q m a (b+527)=(2^b-1)*2^527 := by
  obtain ⟨b,pos,deep,dv,early,pre,full,first⟩ := ile_switch H
  have ip : b+1<a := by omega
  have pair := dor_urt_bound H ip
  have dig := (dor_ste_digits H ip).1
  change endiveDigit (urtX d a (b+1)%15)=true at dig
  rw [pow_succ] at pair
  rw [Nat.sub_mul,one_mul] at first
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at dig
  have one : urtX d a (b+1)=1 := by omega
  have endp := ile_reach (i:=1) (s:=527) (v:=0) H dv deep (by rw [Nat.sub_mul,one_mul,add_zero];exact first)
    (by rw [one];exact ile_walk)
  have cut := (dor_ste_cut (by omega : b+527≤b+528) deep H).2
  rw [show b+528-(b+527)=1 by omega,pow_one] at cut
  have start := (dor_ste_cut (by omega : b≤b+527) (by omega) H).2
  rw [show b+527-b=527 by omega] at start
  have lb := (Nat.le_div_iff_mul_le (by positivity : 0<(2:ℕ)^527)).mp start.ge
  change rdoV q m a (b+528)≤(2^b-1)*2^528+1 at endp
  exact ⟨b,pos,deep,dv,early,pre,by omega⟩

#print axioms ile_offset
#print axioms ile_node
#print axioms ile_reach
#print axioms ile_zeros

end FiveSeedForest
