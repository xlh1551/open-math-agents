import AmbrosiaScale
import AmbrosiaCount
import AmbrosiaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem amb_endpoints (B L N : ℕ) :
    ∃ C H₀ : ℕ, 0<C ∧ ∀ H≥H₀, ∃ W : Finset ℕ, H≤C*W.card*(Nat.log 2 H+1) ∧
      (∀ E∈W, B+L<E ∧ E≤H ∧ E%16=1 ∧
        (∀ p : ℕ, p.Prime → p≤N → E ≡ 1 [MOD 4*p]) ∧
        (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1) ∧
        13*33*Nat.log 2 E+32*L+5120≤32*E ∧
        ∀ h : ℕ, h.Prime → h%4=1 → 4*h≤E+1 → 128*h+33*Nat.log 2 E+32*L≤32*E) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F := by
  let x := B+L+N+2^64
  have big : 2^64≤x := by unfold x;omega
  have large : 400≤x := (by decide : 400≤(2:ℕ)^64).trans big
  have cut : B+L+N≤x := by unfold x;omega
  obtain ⟨R,xr,_,cover,uniform⟩ := amy_uniform big
  have rp : 0<R := by omega
  have pos : 0<2*R := by omega
  have period := amb_period cover
  refine ⟨(64*(2*R))^2*20^2*49*(16*(2*R))^2,
    max ((32*(2*R)*(8*(2*R)))^2) ((64*(2*R)*2^(64*(1000*R)))^2),by positivity,?_⟩
  intro H high
  obtain ⟨coarse,fine⟩ := max_le_iff.mp high
  obtain ⟨J,side,low,top⟩ := allm_scale pos coarse
  obtain ⟨r,step,size,lg⟩ := amb_scale rp fine top
  have mass := amb_many rp (fun p pp le => period p pp (le.trans large))
    side step size (uniform r J step size)
  let W := (ambSet R r J).image (alcNorm (2*R) 0 0)
  refine ⟨W,allm_subset pos side low top (amb_sub R r J) mass,?_,?_⟩
  · intro E mem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    have pair := amb_sub R r J hz
    obtain ⟨lo,hi⟩ := allm_size pos pair
    obtain ⟨ph,moduli,elig⟩ := allm_good (by omega : 16≤x) (dvd_mul_right 2 R) period pair
    have le := hi.trans low
    have bound := (Nat.log_mono_right (b:=2) le).trans lg
    refine ⟨by omega,le,ph,fun p pp small => moduli p pp (by omega),?_,
      amb_gap rp step (by omega) hz rfl bound⟩
    intro p pp dv
    obtain ⟨gt,res⟩ := elig p pp dv
    exact ⟨by omega,res⟩
  intro E me F mf lt
  obtain ⟨z,_,rfl⟩ := mem_image.mp me
  obtain ⟨w,_,rfl⟩ := mem_image.mp mf
  exact alc_separate (2*R) 0 0 z w (by omega : L<2*R) lt

#print axioms amb_endpoints

end FiveSeedForest
