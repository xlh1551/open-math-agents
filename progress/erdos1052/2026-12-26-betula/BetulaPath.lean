import BetulaBlocks
import BetulaFilters

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem btl_step (R : BtlRun e d u g m t f x q a) (ip : k+4≤32) :
    btlStep (bayHeight d%60) (t%60) (e%60) (a-t) k (rdoU d a (k+4))=true := by
  have lb := R.lb
  rw [btlStep,List.all_eq_true]
  intro v hv
  rw [List.mem_range] at hv
  have cut := btl_cut R (by omega : k+(v+1)≤k+4) ip
  rw [show k+4-(k+(v+1))=3-v by omega] at cut
  dsimp only
  rw [cut,Bool.and_eq_true]
  refine ⟨btl_high R (by omega),?_⟩
  have eq := btl_pair R (by omega : k+(v+1)≤32)
  rw [show a+2-t=a-t+2 by omega] at eq
  exact btl_low R eq

theorem btl_follow (R : BtlRun e d u g m t f x q a)
    (n : ℕ) (eq : k+4*n=32) (dv : 4∣k)
    (check : btlTree (bayHeight d%60) (t%60) (e%60) (a-t) n k (rdoU d a k)=true) :
    btlResult (bayHeight d%60) (t%60) (e%60) (a-t) (rdoU d a 32)=true := by
  induction n generalizing k with
  | zero =>
    rw [btlTree,show k=32 by omega] at check
    exact check
  | succ n ih =>
    have pick : ∃ b∈[0,15], rdoU d a (k+4)=16*rdoU d a k+b := by
      rcases btl_block R dv (by omega) with h|h
      · exact ⟨0,by simp,h⟩
      exact ⟨15,by simp,h⟩
    obtain ⟨b,hb,hit⟩ := pick
    rw [btlTree,List.all_eq_true] at check
    specialize check b hb
    rw [←hit,btl_step R (by omega),Bool.not_true,Bool.false_or] at check
    exact ih (by omega) (by omega) check

theorem btl_six (R : BtlRun e d u g m t f x q a) : e%6=1 := by
  obtain ⟨n,S,D,_,rfl,_⟩ := R.bad
  exact D.residue

theorem btl_path (R : BtlRun e d u g m t f x q a) :
    btlResult (bayHeight d%60) (t%60) (e%60) (a-t) (rdoU d a 32)=true := by
  have table := btl_table R.bad R.main
  have late := R.late
  unfold spnLate at late
  have lb := R.lb
  have ub := R.ub
  have dv := R.dv
  have six := btl_six R
  rw [btlTable,List.all_eq_true] at table
  specialize table (t%60) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at table
  specialize table (e%60/6) (List.mem_range.mpr (by omega))
  dsimp only at table
  have phase : ((t%60%4 == 0 && e%60%4 == 1) || (t%60%4 == 3 && e%60%4 == 3))=true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    omega
  rw [show 6*(e%60/6)+1=e%60 by omega,phase,Bool.not_true,Bool.false_or,
    List.all_eq_true] at table
  specialize table (a-t) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)
  have base : ((List.range (a-t+3)).all fun i =>
      btlLow (bayHeight d%60) (t%60) (e%60) i 0)=true := by
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    apply btl_low R (k:=t-1+i)
    rw [add_zero]
    exact btl_base R (by omega)
  have step := btl_step R (by decide : 0+4≤32)
  rw [zero_add,btl_first R] at step
  rw [show (t%60+(a-t))%4=0 by omega,bne_self_eq_false,base,step] at table
  simp only [Bool.not_true,Bool.false_or] at table
  apply btl_follow R (k:=4) 7 (by decide) (by decide)
  rw [btl_first R]
  exact table

theorem btl_cases (R : BtlRun e d u g m t f x q a) :
    (rdoU d a 24=0xf00000 ∧ (a=t+5 ∨ (a=t ∧ t%6=4 ∧ bayHeight d%6=1))) ∨
    (rdoU d a 28=2^28-1 ∧ a=t+1 ∧ t%60=59 ∧ bayHeight d%60=1 ∧
      (e%60=7 ∨ e%60=31 ∨ e%60=43)) := by
  have path := btl_path R
  have lo := R.lb
  have c24 : rdoU d a 32/256=rdoU d a 24 := btl_cut (i:=24) (k:=32) R (by decide) (by decide)
  have c28 : rdoU d a 32/16=rdoU d a 28 := btl_cut (i:=28) (k:=32) R (by decide) (by decide)
  simp only [btlResult,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,c24,c28] at path
  omega

#print axioms btl_step
#print axioms btl_follow
#print axioms btl_six
#print axioms btl_path
#print axioms btl_cases

end FiveSeedForest
