import AjugaLine
import AjugaGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {B C E H K L N P X Y a m s x : ℕ}

def AjgEndpoint (K B L N H E : ℕ) : Prop :=
  B+L<E ∧ E≤H ∧ E%8=1 ∧
    (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
    ∀ h : ℕ, h.Prime → 4*h≤E+1 → 4*h+K*Nat.log 2 E+L≤E

theorem ajg_endpoint (big : B+L+N+16≤x) (above : x<E) (under : E≤2^s)
    (bottom : 2^s≤H) (phase : E%8=1)
    (safe : ∀ p : ℕ, p.Prime → p∣E → x<p ∧ p%6=1)
    (gap : ∀ h : ℕ, h.Prime → 4*h≤E+1 → 4*h+4*C*x≤E+4*x)
    (budget : L+4*x+K*s≤4*C*x) : AjgEndpoint K B L N H E := by
  refine ⟨by omega,under.trans bottom,phase,?_,?_⟩
  · intro p pp dv
    obtain ⟨gt,res⟩ := safe p pp dv
    exact ⟨by omega,res⟩
  intro h hp top
  have bound := gap h hp top
  have log := Nat.log_mono_right (b:=2) under
  rw [Nat.log_pow (by decide : 1<2)] at log
  have saving := Nat.mul_le_mul_left K log
  omega

theorem ajg_number (upper : H<2^(s+1)) (enough : m*(s+1)≤2*a*(m+1)) :
    H^m≤(2^a)^(2*(m+1)) := by
  calc
    _ ≤ (2^(s+1))^m := Nat.pow_le_pow_left upper.le m
    _ = 2^(m*(s+1)) := by rw [←pow_mul,mul_comm (s+1)]
    _ ≤ 2^(2*a*(m+1)) := Nat.pow_le_pow_right (by decide) enough
    _ = _ := by rw [←pow_mul,show 2*a*(m+1)=a*(2*(m+1)) by ring]

theorem ajg_window (grid : AjgGrid (256*(m+1)*K+3) x P X Y)
    (big : B+L+N+16≤x) (lower : 64*(m+1)*x≤s) (upper : s<256*(m+1)*x)
    (bottom : 2^s≤H) (top : H<2^(s+1)) :
    ∃ W : Finset ℕ, H^m≤W.card^(2*(m+1)) ∧
      (∀ E∈W, AjgEndpoint K B L N H E) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F := by
  have xp : 16≤x := by omega
  have px := grid.lower
  obtain ⟨a,space,enough⟩ := ajg_space xp lower
  let W := (Icc 1 (2^a)).image (ajgLine P X Y)
  have card : W.card=2^a := by
    unfold W
    rw [card_image_of_injective _ (ajg_strict X Y (by omega : 0<P)).injective,Nat.card_Icc]
    have : 0 < 2^a := by positivity
    omega
  refine ⟨W,?_,?_,?_⟩
  · rw [card]
    exact ajg_number top enough
  · intro E he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨above,under⟩ := ajg_size xp grid.cap grid.lo grid.hi grid.small
      (mem_Icc.mp hi).2 space
    obtain ⟨phase,safe,gap⟩ := ajg_line grid (by omega) i
    exact ajg_endpoint big above under bottom phase safe gap (ajg_budget K L m s x (by omega) upper)
  intro E he F hf lt
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  exact ajg_separate X Y i j (by omega : L<P) lt

#print axioms ajg_endpoint
#print axioms ajg_number
#print axioms ajg_window

end FiveSeedForest
