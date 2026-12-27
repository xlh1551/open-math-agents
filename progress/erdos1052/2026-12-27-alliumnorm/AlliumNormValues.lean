import AlliumNormImage
import AlliumNormScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H J K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y : ℕ} {z : ℕ×ℕ}

-- This estimate survives any further filtering that keeps at least 1/R of the box.
theorem allm_subset {S : Finset (ℕ×ℕ)} (pos : 0<P) (side : 8*P≤J)
    (low : 3*(16*P*J)^2≤H) (top : H<(64*P*J)^2)
    (sub : S⊆alcPairs P 0 0 J) (mass : J^2≤R*S.card) :
    H≤((64*P)^2*R^2*49*(16*P)^2)*(S.image (alcNorm P 0 0)).card*(Nat.log 2 H+1) := by
  have jp : 0<J := by omega
  have th : 16*P*J≤H := by
    have sq := Nat.le_mul_self (16*P*J)
    rw [pow_two] at low
    omega
  have image := allm_grid pos (S:=S) (fun _ hz => allm_box pos (sub hz))
  have lg := Nat.log_mono_right (b:=2) th
  exact allm_budget jp top mass (image.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right lg 1))))

theorem allm_good (large : 16≤x) (even : 2∣P)
    (period : ∀ p : ℕ, p.Prime → p≤x → p∣P)
    (hz : z∈alcPairs P 0 0 J) :
    alcNorm P 0 0 z%16=1 ∧
      (∀ p : ℕ, p.Prime → p≤x → alcNorm P 0 0 z ≡ 1 [MOD 4*p]) ∧
      ∀ p : ℕ, p.Prime → p∣alcNorm P 0 0 z → x<p ∧ p%6=1 := by
  have phase := allm_phase P z
  refine ⟨?_,?_,?_⟩
  · exact phase.of_dvd (show 16∣8*P from Nat.mul_dvd_mul_left 8 even)
  · intro p pp le
    exact phase.of_dvd (Nat.mul_dvd_mul (by decide : 4∣8) (period p pp le))
  intro p pp dv
  have above : x<p := lt_of_not_ge fun le =>
    allm_avoid pp (dvd_mul_of_dvd_right (period p pp le) 8) z dv
  have co := (mem_filter.mp hz).2
  rw [alc_identity] at dv
  exact ⟨above,ags_order pp (by omega) co dv⟩

theorem allm_values (B L N : ℕ) :
    ∃ C H₀ : ℕ, 0<C ∧ ∀ H≥H₀, ∃ W : Finset ℕ, H≤C*W.card*(Nat.log 2 H+1) ∧
      (∀ E∈W, B+L<E ∧ E≤H ∧ E%16=1 ∧
        (∀ p : ℕ, p.Prime → p≤N → E ≡ 1 [MOD 4*p]) ∧
        (∀ p : ℕ, p.Prime → p∣E → N<p ∧ p%6=1)) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F := by
  let x := B+L+N+16
  let P := 2*x.factorial
  have large : 16≤x := by unfold x;omega
  have xp : B+L+N+16≤P := by
    have := Nat.self_le_factorial x
    change x≤2*x.factorial
    omega
  have pos : 0<P := by omega
  have even : 2∣P := dvd_mul_right _ _
  have period (p : ℕ) (pp : p.Prime) (le : p≤x) : p∣P :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial pp.pos le) _
  refine ⟨(64*P)^2*2^2*49*(16*P)^2,(32*P*(8*P))^2,by positivity,?_⟩
  intro H high
  obtain ⟨J,side,low,top⟩ := allm_scale pos high
  have mass := allm_many pos large
    (fun p pp le => dvd_mul_of_dvd_right (period p pp le) 8) side
  let W := (alcPairs P 0 0 J).image (alcNorm P 0 0)
  refine ⟨W,allm_subset pos side low top (Subset.refl _) mass,?_,?_⟩
  · intro E mem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    obtain ⟨lo,hi⟩ := allm_size pos hz
    obtain ⟨ph,moduli,elig⟩ := allm_good large even period hz
    have nx : N≤x := by unfold x;omega
    refine ⟨by omega,hi.trans low,ph,fun p pp le => moduli p pp (le.trans nx),?_⟩
    intro p pp dv
    obtain ⟨gt,res⟩ := elig p pp dv
    exact ⟨nx.trans_lt gt,res⟩
  intro E me F mf lt
  obtain ⟨z,_,rfl⟩ := mem_image.mp me
  obtain ⟨w,_,rfl⟩ := mem_image.mp mf
  exact alc_separate P 0 0 z w (by omega : L<P) lt

#print axioms allm_subset
#print axioms allm_good
#print axioms allm_values

end FiveSeedForest
