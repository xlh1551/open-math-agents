import ImpatiensTransfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def impLevels (A p : ℕ) : ℕ × ℕ :=
  if A%2=1 then (7,4) else
  if p%8=1 then (11,9) else
  if p%8=3 then (3,3) else
  if p%8=5 then (4,5) else (4,1)

theorem imp_table (bad : PoppyBad e d) (pp : p.Prime)
    (fac : e=p*r) (limit : r≤4*p) (kp : 1≤k) (shift : r=A*(p-1)+2*k+1) :
    ImpBound e d k (impLevels A p).1 (impLevels A p).2 := by
  have dp : p∣e := ⟨r,fac⟩
  obtain ⟨oe,op,_⟩ := imp_data bad dp
  have orr := oe.of_dvd_nat (show r∣e by rw [fac];exact dvd_mul_left _ _)
  have big := (quill_facts bad).2.2.1
  have low : e<4*p^2 := by
    have le : e≤4*p^2 := by rw [fac];nlinarith only [Nat.mul_le_mul_left p limit]
    have odd := Nat.odd_iff.mp oe
    omega
  have base := (Nat.pow_log_le_self 2 (by omega : e≠0)).trans_lt low
  have high : 15<p := by
    by_contra! le
    have := Nat.pow_le_pow_left le 2
    omega
  have sh := imp_shift op orr fac shift
  obtain ⟨aa,bb,cc,dd⟩ := imp_phase (A:=A) (p:=p) orr
  obtain ⟨a3,a15,n3,n5⟩ := imp_cycle (p/2*(r+A))
  have co := fun (c : ℕ) (cp : 0<c) (cl : c≤15) => imp_coprime pp high cp cl
  have pos : ImpSign k ((2:ℤ)^k) 1 18 := Or.inl ⟨rfl,rfl,rfl⟩
  have neg : ImpSign k (-((2:ℤ)^k)) 4 27 := Or.inr ⟨rfl,rfl,rfl⟩
  have odd := Nat.odd_iff.mp orr
  unfold impLevels
  split
  · rename_i ha
    have sig := imp_positive pp op (b:=r+A) (Or.inl (Nat.even_iff.mpr (by omega)))
    have res := imp_plus (co 3 (by decide) (by decide)) sh sig (a3 (aa ha))
    exact imp_transfer bad op dp base kp res pos (by decide)
  rename_i ha
  have ea : A%2=0 := by omega
  have ob : Odd (r+A) := Nat.odd_iff.mpr (by omega)
  split
  · rename_i h
    have sig := imp_positive pp op (b:=r+A) (Or.inr (Or.inl h))
    have res := imp_plus (co 15 (by decide) (by decide)) sh sig (a15 (bb h))
    exact imp_transfer bad op dp base kp res pos (by decide)
  split
  · rename_i h
    have sig := imp_negative pp op ob (Or.inl h)
    have res := imp_minus (co 3 (by decide) (by decide)) sh sig (n3 (cc ea h))
    exact imp_transfer bad op dp base kp res neg (by decide)
  split
  · rename_i h
    have sig := imp_negative pp op ob (Or.inr h)
    have res := imp_minus (co 5 (by decide) (by decide)) sh sig (n5 (dd ea h))
    exact imp_transfer bad op dp base kp res neg (by decide)
  have sig := imp_positive pp op (b:=r+A) (Or.inr (Or.inr (by have := Nat.odd_iff.mp op;omega)))
  have res := imp_plus (co 1 (by decide) (by decide)) sh sig (by unfold Nat.ModEq;rw [Nat.mod_one,Nat.mod_one])
  exact imp_transfer bad op dp base kp res pos (by decide)

#print axioms imp_table

end FiveSeedForest
