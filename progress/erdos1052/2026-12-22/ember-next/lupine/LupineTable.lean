import KnautiaUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lup_table (bad : PoppyBad e d) (pp : p.Prime)
    (fac : e=p*r) (limit : r≤4*p) (shift : r+2*k=A*(p-1)+1) :
    ∃ c R, KnautiaData e p k (knaIndex A p) c R ∧
      (R=1 ∨ (R= -1 ∧ 3≤c ∧ 4*35^2*2^(knaIndex A p)≤(66*c)^2)) := by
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
  have sh : (e+2*k)/2=p/2*(r+A)+0 := by have := kna_shift op orr fac shift;omega
  obtain ⟨aa,bb,cc,dd⟩ := imp_phase (A:=A) (p:=p) orr
  obtain ⟨a3,a15,n3,n5⟩ := imp_cycle (p/2*(r+A))
  have co := fun (c : ℕ) (cp : 0<c) (cl : c≤15) => imp_coprime pp high cp cl
  have odd := Nat.odd_iff.mp orr
  unfold knaIndex
  split
  · rename_i ha
    have sig := imp_positive pp op (b:=r+A) (Or.inl (Nat.even_iff.mpr (by omega)))
    have res := imp_plus (e:=e+2*k) (k:=0) (co 3 (by decide) (by decide)) sh sig (a3 (aa ha))
    exact ⟨_,_,kna_data base op dp res (Or.inl (by norm_num)) (by decide),Or.inl (by norm_num)⟩
  rename_i ha
  have ea : A%2=0 := by omega
  have ob : Odd (r+A) := Nat.odd_iff.mpr (by omega)
  split
  · rename_i h
    have sig := imp_positive pp op (b:=r+A) (Or.inr (Or.inl h))
    have res := imp_plus (e:=e+2*k) (k:=0) (co 15 (by decide) (by decide)) sh sig (a15 (bb h))
    exact ⟨_,_,kna_data base op dp res (Or.inl (by norm_num)) (by decide),Or.inl (by norm_num)⟩
  split
  · rename_i h
    have sig := imp_negative pp op ob (Or.inl h)
    have res := imp_minus (e:=e+2*k) (k:=0) (co 3 (by decide) (by decide)) sh sig (n3 (cc ea h))
    exact ⟨_,_,kna_data base op dp res (Or.inr (by norm_num)) (by decide),Or.inr (by decide)⟩
  split
  · rename_i h
    have sig := imp_negative pp op ob (Or.inr h)
    have res := imp_minus (e:=e+2*k) (k:=0) (co 5 (by decide) (by decide)) sh sig (n5 (dd ea h))
    exact ⟨_,_,kna_data base op dp res (Or.inr (by norm_num)) (by decide),Or.inr (by decide)⟩
  have sig := imp_positive pp op (b:=r+A) (Or.inr (Or.inr (by have := Nat.odd_iff.mp op;omega)))
  have res := imp_plus (e:=e+2*k) (k:=0) (co 1 (by decide) (by decide)) sh sig (by unfold Nat.ModEq;rw [Nat.mod_one,Nat.mod_one])
  exact ⟨_,_,kna_data base op dp res (Or.inl (by norm_num)) (by decide),Or.inl (by norm_num)⟩

#print axioms lup_table

end FiveSeedForest
