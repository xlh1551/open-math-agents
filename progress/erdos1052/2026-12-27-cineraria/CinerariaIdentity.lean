import CinerariaReserve

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ}

def cinGain (x : ℕ) : ℚ := ((x:ℚ)+1)/x

theorem cin_gain {x : ℕ} (pos : 0 < x) : cinGain x = 1 + (1:ℚ)/x := by
  have nz : (x:ℚ) ≠ 0 := by positivity
  rw [cinGain, add_div, div_self nz]

theorem cin_balance (D : Data n S) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    (aubOdd S T : ℚ) * (∏ p ∈ crdOutside n S, cinGain (crdPower n p)) = 2^m := by
  intro T m
  obtain ⟨_, _, _, eq⟩ := crd_range D
  have cast := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at cast
  unfold cinGain
  rw [prod_div_distrib, ←mul_div_assoc]
  have pos : 0 < ∏ p ∈ crdOutside n S, (crdPower n p:ℚ) :=
    prod_pos fun _ pm => by exact_mod_cast crd_pos n pm
  exact (div_eq_iff pos.ne').mpr cast

theorem cin_outside (D : Data n S) :
    let T := sourceForest n S 2
    let m := padicValNat 2 n+1-charge T 2
    (2:ℚ)^m * arnRatio (crdOutside n S \ S) =
      (aubOdd S T : ℚ) * (∏ s ∈ S, cinGain (crdPower n s)) := by
  intro T m
  let O := crdOutside n S
  let G := fun p => cinGain (crdPower n p)
  have cancel : (∏ p ∈ O \ S, G p) * arnRatio (O \ S) = 1 := by
    unfold arnRatio
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro p pm
    obtain ⟨po, out⟩ := mem_sdiff.mp pm
    obtain ⟨same, pr, _⟩ := crl_plain D po out
    have pos := pr.pos
    unfold G cinGain
    rw [same]
    field_simp
  have eq : (aubOdd S T : ℚ) * (∏ p ∈ O, G p) = 2^m := cin_balance D
  have sub : S ⊆ O := crd_cover D
  rw [←eq, ←prod_sdiff sub]
  change (aubOdd S T : ℚ) * ((∏ p ∈ O \ S, G p) * ∏ p ∈ S, G p) * arnRatio (O \ S) =
    (aubOdd S T : ℚ) * ∏ p ∈ S, G p
  rw [mul_assoc, mul_right_comm (∏ p ∈ O \ S, G p), cancel, one_mul]

/-- Exact ratio for all ordinary vertices except 3, split into the binary
forest and the other ordinary primes. -/
theorem cin_identity (D : Data n S) :
    arnRatio (anchorForest n S) * arnRatio (crdOutside n S \ S) =
      (2/3:ℚ) * (1 + 1/2^padicValNat 2 n) * (∏ s ∈ S, cinGain (crdPower n s)) := by
  let T := sourceForest n S 2
  let e := padicValNat 2 n
  let m := e+1-charge T 2
  let M := (aubOdd S T:ℚ)
  let P := arnRatio (anchorForest n S)
  let R := arnRatio (crdOutside n S \ S)
  let X := ∏ s ∈ S, cinGain (crdPower n s)
  have first : 3 * M * P * 2^e = 2 * 2^m * (2^e+1) := chv_identity D
  have second : 2^m * R = M * X := cin_outside D
  apply mul_left_cancel₀ (by positivity : (3:ℚ) * 2^m * 2^e ≠ 0)
  calc
    _ = 3 * P * (2^m * R) * 2^e := by unfold P R; ring
    _ = 3 * M * P * 2^e * X := by rw [second]; ring
    _ = 2 * 2^m * (2^e+1) * X := by rw [first]
    _ = _ := by unfold X e; field_simp

#print axioms cin_gain
#print axioms cin_balance
#print axioms cin_outside
#print axioms cin_identity

end FiveSeedForest
