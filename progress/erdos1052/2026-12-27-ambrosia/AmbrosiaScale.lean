import AmaryllisComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

theorem amb_scale {R H J : ℕ} (rp : 0<R) (high : (64*(2*R)*2^(64*(1000*R)))^2≤H)
    (top : H<(64*(2*R)*J)^2) :
    ∃ r : ℕ, 1000*R≤r ∧ 2^(64*r)≤J ∧ Nat.log 2 H≤131*r := by
  let M := 64*(2*R)
  have mp : 0<M := by dsimp [M]; omega
  have comparison : (M*2^(64*(1000*R)))^2≤(M*J)^2 := high.trans top.le
  have jmin : 2^(64*(1000*R))≤J :=
    Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp comparison) mp
  have seedpos : 0<(2:ℕ)^(64*(1000*R)) := by positivity
  have jp : 0<J := seedpos.trans_le jmin
  have hp : 0<H := (pow_pos (Nat.mul_pos mp seedpos) 2).trans_le high
  let r := Nat.log 2 J/64
  have log_min : 64*(1000*R)≤Nat.log 2 J :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two jp.ne').mpr jmin
  have rmin : 1000*R≤r := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<64)).mpr
    rw [Nat.mul_comm (1000*R) 64]
    exact log_min
  have log_low : 64*r≤Nat.log 2 J := by
    rw [Nat.mul_comm 64 r]
    exact Nat.div_mul_le_self (Nat.log 2 J) 64
  have jlow : 2^(64*r)≤J :=
    (Nat.pow_le_pow_right (by decide : 0<2) log_low).trans (Nat.pow_log_le_self 2 jp.ne')
  have log_high : (Nat.log 2 J).succ≤64*r+64 := by
    change Nat.log 2 J<64*r+64
    simpa only [r, Nat.mul_add, Nat.mul_one] using
      Nat.lt_mul_div_succ (Nat.log 2 J) (by decide : 0<64)
  have jhigh : J<2^(64*r+64) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two J).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) log_high)
  have mcap : M≤2^r := (show M≤r from by dsimp [M]; omega).trans Nat.lt_two_pow_self.le
  have upper : H<2^(131*r) := calc
    H < (M*J)^2 := top
    _ ≤ (2^r*2^(64*r+64))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul mcap jhigh.le) _
    _ = 2^(130*r+128) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    _ ≤ 2^(131*r) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  exact ⟨r,rmin,jlow,((Nat.log_lt_iff_lt_pow Nat.one_lt_two hp.ne').mpr upper).le⟩

#print axioms amb_scale

end FiveSeedForest
