import RuelliaTerminal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rll_full {C S : ℕ → ℕ} (h : Rll C S l) (all : C l+1=2^l) :
    l%4=1 ∧ 2^l*(S l+2)=(C l+1)^2 := by
  have sq : (0:ℕ)^2=2^l*0 := by simp
  have form : C l+0+1=2^l := by omega
  have size : 2^l+2*0=2^l := by omega
  have bound := rll_bounds form size (h.lo l le_rfl) h.last.1 sq.ge (by simp)
  have md := rll_pow l
  have good := h.last.2
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at good
  have up := bound.2.2.2 sq
  exact ⟨by omega,rll_perfect form size sq (by omega)⟩

theorem rll_res (rp : r%4=1) (long : 2*r≤l) (hp : H=2^(l-2*r))
    (form : C+A+1=2^l) (md : 2^l%15=2*A%15) (size : D+2*A=2^l)
    (good : endiveDigit (s%15)=true)
    (lo : D+H≤s+3) (more : C%15≠0 → D+H≤s+2) (up : s+2≤D+H) :
    l%4=3 ∧ 2*r+1≤l ∧ s+2=D+H := by
  have pow := rll_pow l
  have ph := rll_pow (l-2*r)
  rw [←hp] at ph
  have dp : D%15=0 := by omega
  have cp : C%15=0 → l%4=1 := by omega
  have m : (l%4=0 ∧ H%15=4) ∨ (l%4=1 ∧ H%15=8) ∨
      (l%4=2 ∧ H%15=1) ∨ (l%4=3 ∧ H%15=2) := by
    clear form md size pow
    omega
  clear pow ph form md size hp
  simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at good
  omega

theorem rll_missing {C S : ℕ → ℕ} (h : Rll C S l) (r5 : 5≤r) (rl : r≤l) (rp : r%4=1)
    (form : C l+2^(l-r)+1=2^l) :
    l%4=3 ∧ 2*r+1≤l ∧ 2^l*(S l+2)=(C l+1)^2 := by
  obtain ⟨pos,big,md,split⟩ := rll_ratio r5 rl rp rfl rfl
  let D := 2^l-2*2^(l-r)
  have size : D+2*2^(l-r)=2^l := by unfold D;omega
  rcases split with small|⟨long,sq⟩
  · have top : (2^(l-r))^2<2^l*(0+1) := by
      have : 0<(2:ℕ)^l := by positivity
      rw [Nat.zero_add,mul_one]
      omega
    have band := rll_bounds form size (h.lo l le_rfl) h.last.1 (by simp) top
    have dp : D%15=0 := by omega
    have good := h.last.2
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at good
    omega
  have np : 0<(2:ℕ)^l := by positivity
  have top : (2^(l-r))^2<2^l*(2^(l-2*r)+1) := by rw [sq,mul_add,mul_one];omega
  have band := rll_bounds form size (h.lo l le_rfl) h.last.1 sq.ge top
  obtain ⟨mod,le,eq⟩ := rll_res rp long rfl form md size h.last.2 band.1 band.2.1 (band.2.2.2 sq)
  exact ⟨mod,le,rll_perfect form size sq eq⟩

theorem rll_classify {C S : ℕ → ℕ} (h : Rll C S l) (lp : 1≤l) :
    2^l*(S l+2)=(C l+1)^2 ∧
    ((l%4=1 ∧ C l+1=2^l) ∨
      (l%4=3 ∧ ∃ r, 5≤r ∧ r%4=1 ∧ 2*r+1≤l ∧ C l+2^(l-r)+1=2^l)) := by
  rcases rll_shape h lp le_rfl with all|⟨r,r5,rl,rp,form⟩
  · have hit := rll_full h all
    exact ⟨hit.2,Or.inl ⟨hit.1,all⟩⟩
  obtain ⟨md,le,eq⟩ := rll_missing h r5 rl rp form
  exact ⟨eq,Or.inr ⟨md,r,r5,rp,le,form⟩⟩

#print axioms rll_full
#print axioms rll_res
#print axioms rll_missing
#print axioms rll_classify

end FiveSeedForest
