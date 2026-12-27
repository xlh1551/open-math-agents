import AngelicaDivisors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R r J H E : ℕ}

-- As in AlchemillaFiber, the code of one primitive representation relative
-- to another is a subset of the distinct prime divisors of the norm.
theorem agl_fiber (rp : 0<R) (period : ∀ p : ℕ,p.Prime → p≤8192 → p∣2*R)
    (large : 2^21≤Nat.log 2 r) (low : 3*(16*(2*R)*J)^2≤H) (lg : Nat.log 2 H≤131*r)
    (he : E∈(aglSet R r J).image (alcNorm (2*R) 0 0)) :
    ((aglSet R r J).filter fun z => alcNorm (2*R) 0 0 z=E).card ≤ 2^(3*Nat.log 2 r/4) := by
  have sub := (agl_sub R r J).trans (amb_sub R r J)
  obtain ⟨c,hc,ce⟩ := mem_image.mp he
  have pos : 0<2*R := by omega
  have rc := alc_wire pos (sub hc) ce
  have bounds := allm_size pos (sub hc)
  rw [ce] at bounds
  have ep : 0<E := (Nat.zero_le _).trans_lt bounds.1
  have logE := (Nat.log_mono_right (b:=2) (bounds.2.trans low)).trans lg
  have small := agl_divisors rp period large hc ce logE
  have eligible := (allm_good (by decide : 16≤8192) (dvd_mul_right 2 R) period (sub hc)).2.2
  rw [ce] at eligible
  have big : ∀ p : ℕ,p.Prime → p∣E → 3<p := fun p pp dv =>
    lt_trans (by decide : 3<8192) (eligible p pp dv).1
  have inj : ((aglSet R r J).filter fun z => alcNorm (2*R) 0 0 z=E).card ≤
      E.primeFactors.powerset.card := by
    apply card_le_card_of_injOn (alcCode E (2*R) 0 0 c)
    · exact fun _ _ => mem_powerset.mpr (filter_subset _ _)
    intro z hz w hw same
    obtain ⟨mz,ez⟩ := mem_filter.mp hz
    obtain ⟨mw,ew⟩ := mem_filter.mp hw
    exact alc_ident pos ep (alc_wire pos (sub mz) ez) (alc_wire pos (sub mw) ew) rc big same
  rw [card_powerset] at inj
  exact inj.trans (Nat.pow_le_pow_right (by decide) small)

theorem agl_count (rp : 0<R) (period : ∀ p : ℕ,p.Prime → p≤8192 → p∣2*R)
    (large : 2^21≤Nat.log 2 r) (size : 2^(64*r)≤J) (mass : J^2≤20*(ambSet R r J).card)
    (low : 3*(16*(2*R)*J)^2≤H) (lg : Nat.log 2 H≤131*r) :
    J^2 ≤ 40*((aglSet R r J).image (alcNorm (2*R) 0 0)).card*2^(3*Nat.log 2 r/4) := by
  let A := aglSet R r J
  let W := A.image (alcNorm (2*R) 0 0)
  have fibers : ∀ E∈W, (A.filter fun z => alcNorm (2*R) 0 0 z=E).card ≤ 2^(3*Nat.log 2 r/4) :=
    fun _ he => agl_fiber rp period large low lg he
  have total : A.card ≤ W.card*2^(3*Nat.log 2 r/4) := by
    rw [card_eq_sum_card_image (alcNorm (2*R) 0 0) A]
    exact (sum_le_sum fibers).trans (by simp)
  exact (agl_many large size mass).trans ((Nat.mul_le_mul_left 40 total).trans_eq
    (Nat.mul_assoc _ _ _).symm)

#print axioms agl_fiber
#print axioms agl_count

end FiveSeedForest
