import AgeratumGrowth
import AgeratumGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P T X a b c d h i j k m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem agr_long (C B L : ℕ) (cp : 0<C) :
    ∃ x A : ℕ, B+L+16≤x ∧ x<A ∧ 4*(A+C*x)<2^(7*x+1) ∧
      ∀ i∈Icc 1 (C*x), ¬(A+i).Prime := by
  obtain ⟨D,t,x,cut,cd,dx,ht,xx,smooth,big⟩ := agr_parameters C B L
  obtain ⟨R,count,fresh⟩ := agr_lower ht xx
  obtain ⟨A,lo,cap,gap⟩ := agr_gap cp (by omega : 0<t) xx cut cd dx smooth
    (agr_upper C x t xx) count fresh
  refine ⟨x,A,big,?_,agr_top_size (cd.trans dx) (by omega) cap,gap⟩
  exact lt_of_le_of_lt (by nlinarith : x≤x^2) lo

theorem agr_blocks (K B L : ℕ) :
    ∃ E : ℕ, B<E ∧ ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
      E≤padicValNat 2 n → padicValNat 2 n≤E+L →
      4*bayHeight d+K*Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n := by
  obtain ⟨x,A,big,lo,cap,gap⟩ := agr_long (2*K+1) B L (by omega)
  refine ⟨4*(A+(2*K+1)*x)-L,by omega,?_⟩
  intro n d S D free left right
  exact agr_interval D free gap (L:=L) (by omega) (by omega) cap
    (agr_budget K L x (by omega))

theorem agr_prime_gaps (K B L : ℕ) :
    ∃ A : ℕ, B<A ∧ ∀ i∈Icc 1 (K*Nat.log 2 A+L), ¬(A+i).Prime := by
  obtain ⟨x,A,big,lo,cap,gap⟩ := agr_long (7*K+1) B L (by omega)
  have log := Nat.log_lt_of_lt_pow (by omega : A≠0)
    (show A<2^(7*x+1) by omega)
  have sav := Nat.mul_le_mul_left K (Nat.le_of_lt_succ log)
  rw [show K*(7*x)=7*K*x by ring] at sav
  refine ⟨A,by omega,?_⟩
  intro i hi
  obtain ⟨one,le⟩ := mem_Icc.mp hi
  apply gap
  rw [add_mul,one_mul]
  exact mem_Icc.mpr ⟨one,by omega⟩

#print axioms agr_long
#print axioms agr_blocks
#print axioms agr_prime_gaps

end FiveSeedForest
