import AlchemillaBase
open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y z : ℕ}

theorem alc_space (large : 16≤x) (lower : 64*(m+1)*x≤s) :
    ∃ a : ℕ, 16*x≤a ∧ 2*a+20*x+12≤s ∧
      m*(s+1)+(x+1)*(m+1)≤2*a*(m+1) := by
  let a := s/2-16*x
  have slack : (33*x+2)*(m+1)+m≤s := by nlinarith
  have full : 64*x≤s := by nlinarith
  have ub : s≤2*a+32*x+1 := by unfold a;omega
  refine ⟨a,?_,by unfold a;omega,?_⟩
  · unfold a
    omega
  have := Nat.mul_le_mul_right (m+1) ub
  nlinarith

theorem alc_coordinates (grid : AjgGrid C x P X Y) (large : 16≤x)
    (room : 16*x≤a) (idx : i≤2^a) :
    alcU P X i≤2^(a+10*x+5) ∧ alcV P Y i≤2^(a+10*x+5) := by
  have xu : x^4≤2^(10*x) := by
    have h := Nat.pow_le_pow_left x.lt_two_pow_self.le 4
    rw [←pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cap := grid.cap
  have hi := grid.hi
  have vv : 8*Y+1≤2^(10*x+5) := by
    have pos : 0<2^(10*x) := by positivity
    rw [pow_add]
    omega
  have yb : 8*Y+1≤2^a := vv.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have top : P*2^a≤2^(a+10*x) := by
    rw [add_comm a,pow_add]
    exact Nat.mul_le_mul_right _ cap
  have small := grid.small.trans_le ((Nat.mul_le_mul_left P yb).trans top)
  have step := (Nat.mul_le_mul_left P idx).trans top
  have scale : 2^a≤2^(a+10*x) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold alcU alcV
  rw [pow_add _ _ 5]
  constructor <;> omega

theorem alc_bound (grid : AjgGrid C x P X Y) (large : 16≤x) (room : 16*x≤a)
    (i : ℕ) (idx : i∈Icc 1 (2^a)) : alcU P X i≤(2^a)^2 := by
  rw [←pow_mul]
  exact (alc_coordinates grid large room (mem_Icc.mp idx).2).1.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem alc_size {z : ℕ×ℕ} (grid : AjgGrid C x P X Y) (large : 16≤x)
    (room : 16*x≤a) (space : 2*a+20*x+12≤s) (mem : z∈alcPairs P X Y (2^a)) :
    x<alcNorm P X Y z ∧ alcNorm P X Y z≤2^s := by
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp mem).1
  have u := (alc_coordinates grid large room (mem_Icc.mp hi).2).1
  have v := (alc_coordinates grid large room (mem_Icc.mp hj).2).2
  constructor
  · have xl : x≤x^4 := le_self_pow₀ (by omega) (by decide : (4:ℕ)≠0)
    have lo := grid.lo
    unfold alcNorm
    have := ags_large (X:=X+P*z.1) (show x^4<Y+P*z.2 by omega)
    omega
  rw [alc_identity]
  calc
    _ ≤ (2^(a+10*x+5))^2+2^(a+10*x+5)*2^(a+10*x+5)+(2^(a+10*x+5))^2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left u _) (Nat.mul_le_mul u v))
        (Nat.pow_le_pow_left v _)
    _ ≤ (2^(a+10*x+5))^2*2^2 := by rw [←pow_two];omega
    _ = 2^((a+10*x+5)*2+2) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

#print axioms alc_space
#print axioms alc_coordinates
#print axioms alc_bound
#print axioms alc_size

end FiveSeedForest
