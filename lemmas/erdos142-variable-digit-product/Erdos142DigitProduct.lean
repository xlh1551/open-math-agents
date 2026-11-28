import Erdos142ExtremalBridge
import Mathlib.Tactic.Ring

/-! Products of finite sets with no k-term progression, embedded as two
separated digits. Classical digit construction, formalized by @xlh1551. -/
namespace Erdos142DigitProduct
open OAI.Erdos3 Erdos142ExtremalBridge

def encode (q : ℕ) (v : ℕ × ℕ) := v.1+q*(v.2-1)

theorem shifted {q a b : ℕ} (hb : 1≤b) :
    encode q (a,b)+q = a+q*b := by
  have h : b-1+1=b := by omega
  rw [← h] at *
  simp [encode,Nat.mul_add,Nat.add_assoc]

private theorem separate {q a b c x y z M : ℕ} (ha : a∈Finset.Icc 1 M)
    (hb : b∈Finset.Icc 1 M) (hc : c∈Finset.Icc 1 M) (gap : 2*M≤q+1)
    (rel : (a+q*x)+(c+q*z) = 2*(b+q*y)) : x+z=2*y := by
  obtain ⟨alo,ahi⟩ := Finset.mem_Icc.mp ha
  obtain ⟨blo,bhi⟩ := Finset.mem_Icc.mp hb
  obtain ⟨clo,chi⟩ := Finset.mem_Icc.mp hc
  have same : a+c+q*(x+z)=2*b+q*(2*y) := by linarith only [rel,show q*(x+z)=q*x+q*z by ring,show q*(2*y)=2*(q*y) by ring]
  rcases lt_trichotomy (x+z) (2*y) with h|h|h
  · have order := Nat.mul_le_mul_left q (show x+z+1≤2*y by omega)
    rw [Nat.mul_add,Nat.mul_one] at order
    omega
  · exact h
  · have order := Nat.mul_le_mul_left q (show 2*y+1≤x+z by omega)
    rw [Nat.mul_add,Nat.mul_one] at order
    omega

/-- Each upper digit may have a different progression-free fiber. -/
theorem fiber_free {pairs : Finset (ℕ × ℕ)} {B : Finset ℕ} {k M N q : ℕ} (hk : 2≤k)
    (bounds : ∀ v ∈ pairs, v.1 ∈ Finset.Icc 1 M ∧ v.2 ∈ B) (hB : B ⊆ Finset.Icc 1 N)
    (gap : 2*M≤q+1) (fa : ∀ j, APFree {x | (x,j)∈pairs} k) (fb : APFree (B : Set ℕ) k) :
    APFree ((pairs.image (encode q) : Finset ℕ) : Set ℕ) k := by
  classical
  rintro ⟨o,d,hd,progress⟩
  have take (i : ℕ) : ∃ v ∈ pairs, encode q v = o+(i%k)*d :=
    Finset.mem_image.mp (progress _ (Nat.mod_lt _ (by omega)) : o+(i%k)*d ∈ pairs.image (encode q))
  choose v mem val using take
  let x (i : ℕ) := (v i).1
  let y (i : ℕ) := (v i).2
  have xbound (i : ℕ) : x i ∈ Finset.Icc 1 M := (bounds (v i) (mem i)).1
  have yl (i : ℕ) : y i ∈ B := (bounds (v i) (mem i)).2
  have eq (i : ℕ) (hi : i<k) : x i+q*y i = o+i*d+q := by
    rw [← shifted (q:=q) (a:=x i) (Finset.mem_Icc.mp (hB (yl i))).1]
    rw [show (x i,y i)=v i by rfl,val,Nat.mod_eq_of_lt hi]
  have e0 := eq 0 (by omega)
  have e1 := eq 1 (by omega)
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at e0 e1
  have inc : y 0≤y 1 := by
    by_contra! bad
    have order := Nat.mul_le_mul_left q (show y 1+1≤y 0 by omega)
    rw [Nat.mul_add,Nat.mul_one] at order
    have := Finset.mem_Icc.mp (xbound 0)
    have := Finset.mem_Icc.mp (xbound 1)
    omega
  have seq (i : ℕ) (hi : i+2<k) : y i+y (i+2)=2*y (i+1) := by
    apply separate (xbound i) (xbound (i+1)) (xbound (i+2)) gap
    rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)]
    ring
  let e := y 1-y 0
  have linear (i : ℕ) (hi : i<k) : y i=y 0+i*e := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases i with _|i
      · simp
      rcases i with _|i
      · dsimp [e]; omega
      have second := seq i hi
      rw [ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)] at second
      change y (i+2)=y 0+(i+2)*e
      rw [show (i+1)*e=i*e+e by ring] at second
      rw [show (i+2)*e=i*e+e+e by ring]
      omega
  by_cases he : e=0
  · apply fa (y 0)
    refine ⟨x 0,d,hd,fun i hi => ?_⟩
    have h := eq i hi
    rw [linear i hi,he,Nat.mul_zero,Nat.add_zero] at h
    have hxi : x 0+i*d=x i := by omega
    rw [hxi]
    have yi : y i=y 0 := by simp [linear i hi,he]
    change (x i,y 0) ∈ pairs
    rw [← yi]
    exact mem i
  · exact fb ⟨y 0,e,by omega,fun i hi => (linear i hi) ▸ yl i⟩

theorem product_free {A B : Finset ℕ} {k M N q : ℕ} (hk : 2≤k)
    (hA : A ⊆ Finset.Icc 1 M) (hB : B ⊆ Finset.Icc 1 N) (gap : 2*M≤q+1)
    (fa : APFree (A : Set ℕ) k) (fb : APFree (B : Set ℕ) k) :
    APFree (((A ×ˢ B).image (encode q) : Finset ℕ) : Set ℕ) k := by
  apply fiber_free hk (fun v hv => ⟨hA (Finset.mem_product.mp hv).1,(Finset.mem_product.mp hv).2⟩) hB gap _ fb
  intro j
  rintro ⟨a,d,hd,h⟩
  exact fa ⟨a,d,hd,fun i hi => (Finset.mem_product.mp (h i hi)).1⟩

end Erdos142DigitProduct
#print axioms Erdos142DigitProduct.fiber_free
#print axioms Erdos142DigitProduct.product_free
