import TensorModularMinor
import Mathlib.Tactic.Ring

/-! Certify a right-inverse product over a prime field using one exact integer
identity per output row. Bounds on the digits ensure that comparison of
packed integer words certifies every coefficient of the inverse identity. -/

namespace TensorRadix
open Finset Matrix Function
open scoped BigOperators

def pack (B : ℕ) {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ i, v i * B^(i:ℕ)

private theorem pack_succ (B : ℕ) {n : ℕ} (v : Fin (n+1) → ℕ) :
    pack B v = v 0 + B*pack B (fun i => v i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pack_inj {B n : ℕ} (hB : 0 < B) {v w : Fin n → ℕ}
    (hv : ∀ i, v i < B) (hw : ∀ i, w i < B) (h : pack B v=pack B w) : v=w := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [pack_succ,pack_succ] at h
    have h0 := congrArg (· % B) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hv 0),Nat.mod_eq_of_lt (hw 0)] at h0
    have rest : pack B (fun i => v i.succ) = pack B (fun i => w i.succ) := by
      apply Nat.eq_of_mul_eq_mul_left hB
      omega
    have tails := ih (fun i => hv i.succ) (fun i => hw i.succ) rest
    funext i
    exact Fin.cases h0 (fun j => congrFun tails j) i

/-- The word has at most n digits, each strictly less than L, in base B. -/
def smallDigits (B L : ℕ) : (n w : ℕ) → Bool
  | 0,w => w==0
  | n+1,w => decide (w % B < L) && smallDigits B L n (w / B)

theorem unpack_of_check (B L n w : ℕ) (h : smallDigits B L n w = true) :
    ∃ v : Fin n → ℕ, (∀ i, v i < L) ∧ pack B v = w := by
  induction n generalizing w with
  | zero =>
    have hw : w=0 := by simpa [smallDigits] using h
    exact ⟨Fin.elim0,(fun i => i.elim0),by simp [pack,hw]⟩
  | succ n ih =>
    simp only [smallDigits, Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨v,hv,eq⟩ := ih _ h.2
    refine ⟨Fin.cons (w%B) v,Fin.forall_fin_succ.mpr ⟨h.1,hv⟩,?_⟩
    rw [pack_succ]
    simpa [eq] using Nat.mod_add_div w B

/-- The exact packed product and the digit bounds exhibit a modular right inverse. -/
theorem packed_right_inverse {J : Type*} [Fintype J] (p B n : ℕ) (hB : 0<B)
    (L Q : ℕ) (A : Matrix (Fin n) J ℕ) (words : J → ℕ) (quotients : Fin n → ℕ)
    (digits : ∀ j, smallDigits B L n (words j) = true)
    (qd : ∀ i, smallDigits B Q n (quotients i) = true)
    (bounds : ∀ i, (∑ j, A i j)*L < B) (rq : p*Q+1 < B)
    (cert : ∀ i, ∑ j, A i j*words j = B^(i:ℕ) + p*quotients i) :
    ∃ V : Matrix J (Fin n) (ZMod p), A.map (Nat.castRingHom (ZMod p)) * V = 1 := by
  classical
  choose D hD wd using fun j => unpack_of_check B L n (words j) (digits j)
  choose Z hZ qz using fun i => unpack_of_check B Q n (quotients i) (qd i)
  refine ⟨fun j k => (D j k : ZMod p),?_⟩
  ext i k
  let left (q : Fin n) := ∑ j, A i j*D j q
  let right (q : Fin n) := (if i=q then 1 else 0) + p*Z i q
  have hl (q : Fin n) : left q < B := by
    apply lt_of_le_of_lt _ (bounds i)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hD j q).le
  have hr (q : Fin n) : right q < B := by
    dsimp [right]
    have hz := Nat.mul_le_mul_left p (hZ i q).le
    split <;> omega
  have leq : pack B left = ∑ j, A i j*words j := by
    simp only [pack,left,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← wd j,pack,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have req : pack B right = B^(i:ℕ) + p*quotients i := by
    rw [← qz i]
    simp [pack,right,add_mul,ite_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have same := congrFun (pack_inj hB hl hr (leq.trans ((cert i).trans req.symm))) k
  change (∑ j, A i j*D j k) = (if i=k then 1 else 0)+p*Z i k at same
  have modp := congrArg (fun x : ℕ => (x:ZMod p)) same
  change (∑ j, (A i j : ZMod p)*(D j k : ZMod p)) = if i=k then 1 else 0
  simpa [Matrix.map_apply, apply_ite] using modp

#print axioms packed_right_inverse
end TensorRadix
