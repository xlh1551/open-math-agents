import AngelicaCount
import AngelicaScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem agl_points (B L N t : ℕ) (threshold : 2^21≤t) :
    ∃ C H₀ : ℕ, 0<C ∧ ∀ H≥H₀, ∃ W : Finset ℕ, H^4≤C*W.card^4*(Nat.log 2 H)^3 ∧
      (∀ E∈W, B+L<E ∧ E≤H ∧ E%16=1 ∧
        4*E.primeFactors.card≤3*Nat.log 2 (Nat.log 2 E) ∧
        (∀ p : ℕ, p.Prime → p≤N → E ≡ 1 [MOD 4*p]) ∧
        (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
        13*33*Nat.log 2 E+32*L+5120≤32*E ∧
        ∀ h : ℕ, h.Prime → h%4=1 → 4*h≤E+1 → 128*h+33*Nat.log 2 E+32*L≤32*E) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F := by
  let x := B+L+N+2^64+2^t
  have xt : 2^t≤x := by unfold x;omega
  have big : 2^64≤x := (Nat.le_add_left _ (B+L+N)).trans (Nat.le_add_right _ (2^t))
  have large : 8192≤x := (by decide : 8192≤(2:ℕ)^64).trans big
  have cut : B+L+N≤x := (Nat.le_add_right _ (2^64)).trans (Nat.le_add_right _ (2^t))
  obtain ⟨R,xr,_,cover,uniform⟩ := amy_uniform big
  have rp : 0<R := by omega
  have pos : 0<2*R := by omega
  have period := amb_period cover
  refine ⟨(64*(2*R))^8*40^4,
    max ((32*(2*R)*(8*(2*R)))^2) ((64*(2*R)*2^(64*(1000*R)))^2),by positivity,?_⟩
  intro H high
  obtain ⟨coarse,fine⟩ := max_le_iff.mp high
  obtain ⟨J,side,low,top⟩ := allm_scale pos coarse
  obtain ⟨r,step,size,lg⟩ := amb_scale rp fine top
  have mass := amb_many rp (fun p pp le => period p pp (le.trans (by omega : 400≤x)))
    side step size (uniform r J step size)
  have boundT : 2^21≤Nat.log 2 r := threshold.trans
    (Nat.le_log_of_pow_le Nat.one_lt_two (xt.trans (by omega)))
  have pr : ∀ p : ℕ,p.Prime → p≤8192 → p∣2*R :=
    fun p pp le => period p pp (le.trans large)
  let W := (aglSet R r J).image (alcNorm (2*R) 0 0)
  have count := agl_count rp pr boundT size mass low lg
  refine ⟨W,agl_scale rp step size low top count,?_,?_⟩
  · intro E mem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    have surv := agl_sub R r J hz
    have pair := amb_sub R r J surv
    obtain ⟨lo,hi⟩ := allm_size pos pair
    obtain ⟨ph,moduli,elig⟩ := allm_good (by omega : 16≤x) (dvd_mul_right 2 R) period pair
    have le := hi.trans low
    have bound := (Nat.log_mono_right (b:=2) le).trans lg
    have factors := agl_divisors rp pr boundT hz rfl bound
    have emin := amb_high rp surv rfl
    have ll : r≤Nat.log 2 (alcNorm (2*R) 0 0 z) := by
      apply Nat.le_log_of_pow_le Nat.one_lt_two
      exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r≤31*r)).trans (by omega)
    have dl := Nat.log_mono_right (b:=2) ll
    refine ⟨by omega,le,ph,by omega,fun p pp small => moduli p pp (by omega),?_,
      amb_gap rp step (by omega) surv rfl bound⟩
    intro p pp dv
    obtain ⟨gt,res⟩ := elig p pp dv
    exact ⟨by omega,res⟩
  intro E me F mf lt
  obtain ⟨z,_,rfl⟩ := mem_image.mp me
  obtain ⟨w,_,rfl⟩ := mem_image.mp mf
  exact alc_separate (2*R) 0 0 z w (by omega : L<2*R) lt

theorem agl_endpoints (B L N : ℕ) :
    ∃ C H₀ : ℕ, 0<C ∧ ∀ H≥H₀, ∃ W : Finset ℕ, H^4≤C*W.card^4*(Nat.log 2 H)^3 ∧
      (∀ E∈W, B+L<E ∧ E≤H ∧ E%16=1 ∧
        4*E.primeFactors.card≤3*Nat.log 2 (Nat.log 2 E) ∧
        (∀ p : ℕ, p.Prime → p≤N → E ≡ 1 [MOD 4*p]) ∧
        (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
        13*33*Nat.log 2 E+32*L+5120≤32*E ∧
        ∀ h : ℕ, h.Prime → h%4=1 → 4*h≤E+1 → 128*h+33*Nat.log 2 E+32*L≤32*E) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F :=
  agl_points B L N _ le_rfl

#print axioms agl_points
#print axioms agl_endpoints

end FiveSeedForest
