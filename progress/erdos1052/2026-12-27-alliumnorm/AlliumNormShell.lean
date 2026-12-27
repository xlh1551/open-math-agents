import AlliumNormCode

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {U V A B k c d l T : ℕ} {S : Finset (ℕ×ℕ)}

def allmShell (T b : ℕ) : Finset (ℕ×ℕ×ℕ×ℕ) :=
  (Icc 1 (2^(b+1))) ×ˢ ((Icc 1 (2^(b+1))) ×ˢ
    ((Icc 1 (T/2^b)) ×ˢ (Icc 1 (6*T/2^b))))

def allmCodes (T : ℕ) : Finset (ℕ×ℕ×ℕ×ℕ) :=
  (range (Nat.log 2 T+1)).biUnion (allmShell T)

theorem allm_shell_card (T b : ℕ) : (allmShell T b).card≤24*T^2 := by
  simp only [allmShell,card_product,Nat.card_Icc,Nat.add_sub_cancel]
  calc
    _ = 4*((T/2^b*2^b)*(6*T/2^b*2^b)) := by rw [pow_succ];ring
    _ ≤ 4*(T*(6*T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))
    _ = _ := by ring

theorem allm_codes_card (T : ℕ) :
    (allmCodes T).card≤24*T^2*(Nat.log 2 T+1) := by
  have bound := card_biUnion_le_card_mul (range (Nat.log 2 T+1)) (allmShell T)
    (24*T^2) (fun b _ => allm_shell_card T b)
  rw [card_range,mul_comm] at bound
  exact bound

theorem allm_code_mem (cp : 0<c) (dp : 0<d) (kp : 0<k) (lp : 0<l)
    (ku : k*c≤T) (kv : k*d≤T) (lu : c*l≤6*T) (lv : d*l≤6*T) :
    (c,d,k,l)∈allmCodes T := by
  let r := max c d
  let b := Nat.log 2 r
  have cr : c≤r := le_max_left _ _
  have dr : d≤r := le_max_right _ _
  have kr : k*r≤T := by
    rcases le_total c d with h|h
    · rwa [show r=d from max_eq_right h]
    · rwa [show r=c from max_eq_left h]
  have lr : l*r≤6*T := by
    rw [mul_comm]
    rcases le_total c d with h|h
    · rwa [show r=d from max_eq_right h]
    · rwa [show r=c from max_eq_left h]
  have rt : r≤T := (Nat.le_mul_of_pos_left r kp).trans kr
  have bt : b≤Nat.log 2 T := Nat.log_mono_right rt
  have low : 2^b≤r := Nat.pow_log_le_self 2 (by omega : r≠0)
  have high : r<2^(b+1) := Nat.lt_pow_succ_log_self (by decide) r
  have kk : k≤T/2^b := (Nat.le_div_iff_mul_le (by positivity)).mpr
    ((Nat.mul_le_mul_left _ low).trans kr)
  have ll : l≤6*T/2^b := (Nat.le_div_iff_mul_le (by positivity)).mpr
    ((Nat.mul_le_mul_left _ low).trans lr)
  refine mem_biUnion.mpr ⟨b,mem_range.mpr (by omega),?_⟩
  simp only [allmShell,mem_product,mem_Icc]
  omega

theorem allm_encode (sub : S⊆(Icc 1 T) ×ˢ (Icc 1 T)) {a : (ℕ×ℕ)×(ℕ×ℕ)}
    (ha : a∈allmForward S) : ∃ w∈allmCodes T, AllmFits a w := by
  rcases a with ⟨⟨U,V⟩,⟨A,B⟩⟩
  obtain ⟨mem,lt⟩ := mem_filter.mp ha
  obtain ⟨pairs,eq⟩ := mem_filter.mp mem
  obtain ⟨z,w⟩ := mem_product.mp pairs
  have box₁ := sub z
  have box₂ := sub w
  simp only [mem_product,mem_Icc] at box₁ box₂
  change A<U at lt
  change U^2+U*V+V^2=A^2+A*B+B^2 at eq
  obtain ⟨c,d,k,cp,dp,kp,co,u,v⟩ := allm_split lt (allm_down eq lt)
  obtain ⟨l,lp,x,y⟩ := allm_sums eq cp kp co u v
  exact ⟨(c,d,k,l),allm_code_mem cp dp kp lp (by omega) (by omega) (by omega)
    (by omega),u,v,x,y⟩

#print axioms allm_shell_card
#print axioms allm_codes_card
#print axioms allm_code_mem
#print axioms allm_encode

end FiveSeedForest
