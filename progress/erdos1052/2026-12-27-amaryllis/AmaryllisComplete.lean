import AmaryllisOffset
import AmaryllisTotal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B M δ N R r u v p : ℕ} {W : Finset (ℕ×ℕ)}

noncomputable def amySlice (R r N u : ℕ) : Finset (ℕ×ℕ) :=
  (alnBox N).filter fun z => ∃ h : ℕ, h.Prime ∧
    allmNorm (16*R*z.1,16*R*z.2+1)=4*h+(16*u+13) ∧ 2^(31*r)<h

noncomputable def amyBad (R r N : ℕ) : Finset (ℕ×ℕ) :=
  (amyKept R (17*r/2)).biUnion (amySlice R r N)

theorem amy_mem {z : ℕ×ℕ} (hz : z∈alnBox N) (hu : u<17*r/2) (co : R.Coprime (4*u+3))
    {h : ℕ} (pr : h.Prime) (eq : allmNorm (16*R*z.1,16*R*z.2+1)=4*h+(16*u+13))
    (high : 2^(31*r)<h) : z∈amyBad R r N :=
  mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr hu,co⟩,
    mem_filter.mpr ⟨hz,h,pr,eq,high⟩⟩

theorem amy_bad (rp : 0<R) (odd : Odd R) (big : 2^64≤B)
    (cover : ∀ p : ℕ, p.Prime → p≤B → p∣16*R)
    (rho : (10000:ℚ)≤B*alyEuler (16*R)) (large : 1000*R≤r) (size : 2^(64*r)≤N) :
    800*(amyBad R r N).card ≤ 707*N^2 := by
  let S := amyKept R (17*r/2)
  let c := 20*(r:ℚ)*alyEuler (16*R)
  have pos : 0<c := by
    have er := aly_euler_pos (16*R)
    have hr : 0<r := by omega
    unfold c
    positivity
  have cv : AlyCover (16*R) := fun p hp sm => cover p hp (sm.trans big)
  have each (u : ℕ) (_hu : u∈S) :
      c*(amySlice R r N u).card ≤ (101/100:ℚ)*N^2*amyF (16*R) (16*u+13) :=
    amy_offset (by positivity) (by omega) cv (by omega) size
      (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have cr : (amyBad R r N).card ≤ ∑ u∈S,(amySlice R r N u).card := card_biUnion_le
  have cq : ((amyBad R r N).card:ℚ) ≤ ∑ u∈S,((amySlice R r N u).card:ℚ) := by
    exact_mod_cast cr
  have all := amy_total rp odd ((by decide : 4≤(2:ℕ)^64).trans big) cover rho large
  have bound : c*(amyBad R r N).card ≤ c*((707:ℚ)/800*N^2) := by
    calc
      _ ≤ c*(∑ u∈S,((amySlice R r N u).card:ℚ)) := mul_le_mul_of_nonneg_left cq pos.le
      _ = ∑ u∈S,c*(amySlice R r N u).card := Finset.mul_sum _ _ _
      _ ≤ ∑ u∈S,(101/100:ℚ)*N^2*amyF (16*R) (16*u+13) := sum_le_sum each
      _ = (101/100:ℚ)*N^2*(∑ u∈S,amyF (16*R) (16*u+13)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (101/100:ℚ)*N^2*((35/2:ℚ)*r*alyEuler (16*R)) := mul_le_mul_of_nonneg_left all (by positivity)
      _ = _ := by unfold c; ring
  have le := le_of_mul_le_mul_left bound pos
  have ans : 800*((amyBad R r N).card:ℚ) ≤ 707*(N:ℚ)^2 := by linarith only [le]
  exact_mod_cast ans

theorem amy_uniform (big : 2^64≤B) :
    ∃ R : ℕ, B≤R ∧ Odd R ∧ (∀ p : ℕ, p.Prime → p≤B → p∣16*R) ∧
      ∀ r N : ℕ, 1000*R≤r → 2^(64*r)≤N → 800*(amyBad R r N).card ≤ 707*N^2 := by
  obtain ⟨R,br,odd,cover,rho⟩ := amy_period big
  exact ⟨R,br,odd,cover,fun _ _ large size => amy_bad (by omega) odd big cover rho large size⟩

#print axioms amy_mem
#print axioms amy_bad
#print axioms amy_uniform

end FiveSeedForest
