import JacarandaUnit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem jacaranda_gap (bad : PoppyBad e d) (ep : e.Prime) (odd : A%2=1)
    (res : A*e ≡ c [MOD 2^((Nat.log 2 e+1)/2)]) (low : c≤2^L)
    (high : 447+5*Nat.log 2 A<18*Nat.log 2 (Nat.log 2 e)) :
    2*bayWidth d+Nat.log 2 e+Nat.log 2 A≤e+L := by
  have limit := jacaranda_prime bad ep odd res high
  dsimp only at limit
  have pow := Nat.pow_log_le_self 2 (show A≠0 by omega)
  let b := e-2*bayWidth d-Nat.log 2 e
  have step := Nat.mul_le_mul_right (2^b) (Nat.mul_le_mul_left 17 low)
  rw [mul_assoc 17 (2^L),←pow_add] at step
  have strict : 2^Nat.log 2 A<2^(L+b+1) := by
    rw [pow_succ]
    unfold b at *
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp strict
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,H⟩ := ginger_data D free ep fail
  have := H.dist
  unfold b at *
  omega

theorem jacaranda_prime_height (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (odd : A%2=1) (low : c≤2^L) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    A*e ≡ c [MOD 2^((s+1)/2)] →
    447+5*Nat.log 2 A<18*Nat.log 2 s →
    e+L<2*bayWidth d+s+Nat.log 2 A →
    4*bayHeight d+s≤e+15 := by
  intro e s res high near
  by_contra! fail
  exact near.not_ge (jacaranda_gap (d:=d) ⟨n,S,D,free,rfl,fail⟩ ep odd res low high)

theorem jacaranda_eventually (L b : ℕ) :
    ∃ s₀ : ℕ, ∀ e d : ℕ, ∀ r : ℤ, PoppyBad e d →
      (2:ℤ)^(e/2) ≡ r [ZMOD e] → |r|≤180 → e%2^((Nat.log 2 e+1)/2)≤2^L →
      s₀≤Nat.log 2 e → 2*bayWidth d+Nat.log 2 e+b≤e := by
  refine ⟨2^((5*(b+L)+454)/18),?_⟩
  intro e d r bad half sm low high
  have gain := jacaranda_suffix bad half sm low
  dsimp only at gain
  have step := Nat.le_log_of_pow_le (by decide : 1<2) high
  have gap := (freesia_failure bad half sm).1
  omega

#print axioms jacaranda_gap
#print axioms jacaranda_prime_height
#print axioms jacaranda_eventually

end FiveSeedForest
