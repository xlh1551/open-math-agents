import AmbrosiaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {R r J E L h u n d : ℕ} {z : ℕ×ℕ} {S : Finset ℕ}

theorem amb_coprime (rp : 0<R) (phase : E ≡ 1 [MOD 16*R])
    (hp : h.Prime) (rh : R<h) (shape : E=4*h+(16*u+13)) :
    R.Coprime (4*u+3) := by
  have md : 4*(h+(4*u+3))+1 ≡ 0+1 [MOD 4*R] := by
    rw [show 4*(h+(4*u+3))+1=E by rw [shape];ring,zero_add]
    exact phase.of_dvd (Nat.mul_dvd_mul (by decide : 4∣16) (dvd_refl R))
  have cut : 4*R∣4*(h+(4*u+3)) :=
    Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 md)
  have total : R∣h+(4*u+3) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) cut
  by_contra bad
  obtain ⟨p,pp,pR,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have ph : p∣h := (Nat.dvd_add_left pv).mp (pR.trans total)
  have eq := (Nat.prime_dvd_prime_iff_eq pp hp).mp ph
  have le := Nat.le_of_dvd rp pR
  omega

-- These are precisely the offsets counted by the prime sieve.
theorem amb_detect (rp : 0<R) (large : 1000*R≤r) (small : 2*L≤r)
    (hz : z∈ambSet R r J) (eq : alcNorm (2*R) 0 0 z=E) (lg : Nat.log 2 E≤131*r)
    (hp : h.Prime) (res : h%4=1) (top : 4*h≤E+1)
    (bad : 32*E<128*h+33*Nat.log 2 E+32*L) : z∈amyBad R r J := by
  have high := amb_high rp hz eq
  have power : 31*r<2^(31*r) := Nat.lt_two_pow_self
  have above : 2^(31*r)<h := by omega
  have phase := amb_phase R z
  rw [eq] at phase
  have rem : E%16=1 := phase.of_dvd (dvd_mul_right 16 R)
  let u := (E-4*h)/16
  have shape : E=4*h+(16*u+13) := by unfold u;omega
  have range : u<17*r/2 := by omega
  have co := amb_coprime rp phase hp (by omega) shape
  obtain ⟨_,_,i,j,_⟩ := mem_filter.mp hz
  have box : z∈alnBox J := mem_product.mpr ⟨mem_range.mpr i,mem_range.mpr j⟩
  exact amy_mem box range co hp ((amb_norm R z).symm.trans (eq.trans shape)) above

theorem amb_gap (rp : 0<R) (large : 1000*R≤r) (small : 2*L≤r)
    (hz : z∈ambSet R r J) (eq : alcNorm (2*R) 0 0 z=E) (lg : Nat.log 2 E≤131*r) :
    13*33*Nat.log 2 E+32*L+5120≤32*E ∧
    ∀ h : ℕ,h.Prime → h%4=1 → 4*h≤E+1 → 128*h+33*Nat.log 2 E+32*L≤32*E := by
  have high := amb_high rp hz eq
  have power : 31*r<2^(31*r) := Nat.lt_two_pow_self
  refine ⟨by omega,?_⟩
  intro h hp res top
  exact le_of_not_gt fun bad => (mem_filter.mp hz).2.2.2.2
    (amb_detect rp large small hz eq lg hp res top bad)

open FiveNoFive FiveSuccessorCatalog

theorem amb_height (D : Data n S) (free : CamelliaFree n S d)
    (right : padicValNat 2 n≤E) (left : E≤padicValNat 2 n+L)
    (gap : 13*33*Nat.log 2 E+32*L+5120≤32*E ∧
      ∀ h : ℕ,h.Prime → h%4=1 → 4*h≤E+1 → 128*h+33*Nat.log 2 E+32*L≤32*E) :
    128*bayHeight d+33*Nat.log 2 (padicValNat 2 n)≤32*padicValNat 2 n := by
  by_contra! bad
  have cmp := Nat.log_mono_right (b:=2) right
  have threshold := gap.1
  have near : 3*padicValNat 2 n+40≤13*bayHeight d := by omega
  have phase := ado_phase D free near
  have top := fern_candidate D free
  have bound := gap.2 _ (camellia_leaf D free).2.1 phase (by omega)
  omega

#print axioms amb_coprime
#print axioms amb_detect
#print axioms amb_gap
#print axioms amb_height

end FiveSeedForest
