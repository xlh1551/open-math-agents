import TrilliumPhase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def urtX (d a i : ℕ) := 2^i-1-rdoU d a i

theorem urt_cut (H : RdoRun e d u g m t f x q a) (le : i≤k) (hi : k<a) :
    urtX d a k/2^(k-i)=urtX d a i := by
  have km := (rdo_top H hi).2
  have im := (rdo_top H (le.trans_lt hi)).2
  have ep : 2^i*2^(k-i)=2^k := by rw [←pow_add,Nat.add_sub_of_le le]
  have pos : 0<2^(k-i) := by positivity
  obtain ⟨lo,up⟩ := nerine_floor (rdoU d a k) pos
  rw [(ste_cut le hi H).1] at lo up
  have eq : urtX d a i*2^(k-i)+(rdoU d a i+1)*2^(k-i)=2^k := by
    rw [←add_mul,show urtX d a i+(rdoU d a i+1)=2^i by unfold urtX;omega,ep]
  rw [add_mul,one_mul] at eq up
  have h : urtX d a k+rdoU d a k+1=2^k := by unfold urtX;omega
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_eq_add_one,add_mul,one_mul]
    omega
  exact (Nat.le_div_iff_mul_le pos).mpr (by omega)

theorem urt_avoid (H : RdoRun e d u g m t f x q a) (ip : i<a) (mem : p∈[7,11,13,31,41]) :
    ¬p∣urtX d a i+1 := by
  have rm := H.room
  obtain ⟨hl,dv,_⟩ := tri_phase H
  have high := nym_high H.bad H.main hl.symm (by omega : a+i≤m)
  obtain ⟨eq,bound⟩ := rdo_top H ip
  rw [eq,nymHigh,List.all_eq_true] at high
  specialize high p mem
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at high
  have cycle : 2^60 ≡ 1 [MOD p] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  have md := (nym_reduce cycle (show 0=a%60 by omega)).mul_right (2^i)
  rw [pow_zero,one_mul,←pow_add] at md
  intro hit
  have z : urtX d a i+1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hit
  have s := z.add_left (rdoU d a i)
  rw [show rdoU d a i+(urtX d a i+1)=2^i by unfold urtX;omega,add_zero] at s
  rw [pow_add 2 1,pow_one,two_mul] at high
  exact high ((md.trans s).symm.add_left (2^(a+i)))

theorem urt_table (cap : X≤512)
    (r3 : endiveDigit (X/64%15)=true) (r4 : endiveDigit (X/32%15)=true)
    (r8 : endiveDigit (X/2%15)=true) (p5 : ¬31∣X/16+1)
    (p9 : ¬7∣X+1) : X/32≤7 ∨ X=511 := by
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at r3 r4 r8
  have t : X/32≤7 ∨ X/32=15 := by omega
  rcases t with t|t
  · exact Or.inl t
  have ne : X/16≠30 := by intro e;rw [e] at p5;exact p5 (by decide)
  have a : X/16=31 := by omega
  have b : X/2=255 := by omega
  have ne9 : X≠510 := by intro e;rw [e] at p9;exact p9 (by decide)
  omega

theorem urt_bound (H : RdoRun e d u g m t f x q a) (ip : i<a) :
    rdoV q m a i+urtX d a i+1≥2^i ∧ rdoV q m a i+urtX d a i≤2^i ∧
    rdoV q m a i<2^i := by
  have ub := (rdo_top H ip).2
  have pair := (rdo_pair H ip).2
  have ap := H.ap
  have z := (ste_cut (by decide : 0≤1) (by omega) H).2
  rw [(ste_one H).1] at z
  have k := (ste_cut (Nat.zero_le i) ip H).2
  rw [Nat.sub_zero] at k
  have lo : rdoV q m a i<2^i :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0<2^i)).mp (by omega : rdoV q m a i/2^i<1) |>.trans_le
      (by rw [one_mul])
  unfold urtX
  omega

theorem urt_block (H : RdoRun e d u g m t f x q a) (deep : b+9<a) (dv : 4∣b)
    (start : rdoV q m a b+1=2^b) :
    rdoV q m a (b+4)+1=2^(b+4) ∨ rdoV q m a (b+8)+256=2^(b+8) := by
  have cap : urtX d a (b+9)≤512 := by
    have low := (ste_cut (by omega : b≤b+9) deep H).2
    have hi := (urt_bound H deep).2.1
    rw [pow_add] at hi
    rw [show b+9-b=9 by omega] at low
    omega
  have get : ∀ i, i≤9 → endiveDigit (urtX d a (b+9)/2^(9-i)%15)=true := by
    intro i ie
    rw [show 9-i=b+9-(b+i) by omega,urt_cut H (by omega) deep]
    exact (ste_digits H (by omega : b+i<a)).1
  have prime := urt_avoid H (by omega : b+5<a) (by decide : 31∈[7,11,13,31,41])
  rw [←urt_cut H (by omega : b+5≤b+9) deep,show b+9-(b+5)=4 by omega] at prime
  have last := urt_avoid H deep (by decide : 7∈[7,11,13,31,41])
  rcases urt_table cap (get 3 (by decide)) (get 4 (by decide)) (get 8 (by decide)) prime last with h|h
  · left
    have four := urt_bound H (by omega : b+4<a)
    have cut := urt_cut H (by omega : b+4≤b+9) deep
    rw [show b+9-(b+4)=5 by omega] at cut
    have phase := nerine_cycle (b+4)
    rw [show (b+4)%4=0 by omega] at phase
    have digit := (ste_digits H (by omega : b+4<a)).2
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    omega
  right
  have last := urt_bound H deep
  have cut := (ste_cut (by omega : b+8≤b+9) deep H).2
  rw [show b+9-(b+8)=1 by omega] at cut
  rw [show 2^(b+9)=2^(b+8)*2 by rw [←pow_succ]] at last
  omega

#print axioms urt_cut
#print axioms urt_avoid
#print axioms urt_table
#print axioms urt_bound
#print axioms urt_block

end FiveSeedForest
