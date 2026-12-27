import TithoniaAll

open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

def TClBudget (R T U G A K f : ℕ) : Prop :=
  ∃ t : ℕ, 144≤R ∧ 2*R≤A ∧ K≤A ∧ U≤2*K ∧ G≤A+K ∧ A+K≤4*R ∧
    2*A+(11+2*t)-1≤T ∧ A+K+1≤672*(t+1) ∧ U+1≤224*(t+1) ∧
    (U+1)/2+20+2*t≤K ∧ K+6+3*t≤f ∧ (10*R+17)/18+32+4*t≤f

variable {A G K N R T U f t : ℕ}

theorem tcl_size {c : ℕ} (h : N≤c*(t+1)) : N≤c*2^t :=
  h.trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=t))))

theorem tcl_size_power (h : N≤672*(t+1)) : N≤2^(10+t) := by
  refine (tcl_size h).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (by decide)

theorem tcl_base (h : N+1≤672*(t+1)) : N+1≤2^(11+2*t) :=
  (tcl_size_power h).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem tcl_pos_budget (h : TClBudget R T U G A K f) :
    40*(A+K+1)^2*(U+1)*
      ((A+K+1)*((A+K+1)*2^((U+1)/2))+2^(K+1)+(A+K+1)) ≤ 2^(28+f) := by
  obtain ⟨t, _, _, _, _, _, _, _, hn, hu, hk, hf, _⟩ := h
  let N := A+K+1
  let L := (U+1)/2
  change 40*N^2*(U+1)*(N*(N*2^L)+2^(K+1)+N) ≤ 2^(28+f)
  have boundN : N≤672*2^t := tcl_size hn
  have boundU : U+1≤224*2^t := tcl_size hu
  have powerN : N≤2^(10+t) := tcl_size_power hn
  have index : N*(N*2^L)≤2^K := calc
    _ = N^2*2^L := by ring
    _ ≤ (2^(10+t))^2*2^L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left powerN 2)
    _ = 2^(L+20+2*t) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
  have last : N≤2^K := powerN.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have length : N*(N*2^L)+2^(K+1)+N≤4*2^K := by
    rw [pow_succ]
    omega
  calc
    _ ≤ 40*(672*2^t)^2*(224*2^t)*(4*2^K) :=
      Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left boundN 2)) boundU) length
    _ = (160*672^2*224)*((2^t)^3*2^K) := by ring
    _ ≤ 2^34*((2^t)^3*2^K) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(34+3*t+K) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem tcl_zero_budget (h : TClBudget R T U G A K f) :
    4*(A+K+1)^3*(U+1)*776057*2^((10*R+17)/18) ≤ 2^(26+f) := by
  obtain ⟨t, _, _, _, _, _, _, _, hn, hu, _, _, hf⟩ := h
  let N := A+K+1
  let M := (10*R+17)/18
  change 4*N^3*(U+1)*776057*2^M ≤ 2^(26+f)
  have boundN : N≤672*2^t := tcl_size hn
  have boundU : U+1≤224*2^t := tcl_size hu
  calc
    _ ≤ 4*(672*2^t)^3*(224*2^t)*776057*2^M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left boundN 3)) boundU))
    _ = (4*672^3*224*776057)*((2^t)^4*2^M) := by ring
    _ ≤ 2^58*((2^t)^4*2^M) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(58+4*t+M) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

#print axioms tcl_size
#print axioms tcl_size_power
#print axioms tcl_base
#print axioms tcl_pos_budget
#print axioms tcl_zero_budget

end FiveSeedForest
