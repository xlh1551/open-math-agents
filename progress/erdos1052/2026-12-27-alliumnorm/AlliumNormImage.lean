import AlliumNormPairs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {T P X Y : ℕ} {S : Finset (ℕ×ℕ)}

theorem allm_fiber (S : Finset (ℕ×ℕ)) (E : ℕ) :
    ((allmPairs S).filter fun a => allmNorm a.1=E) =
      (S.filter fun z => allmNorm z=E) ×ˢ (S.filter fun z => allmNorm z=E) := by
  ext a
  simp only [allmPairs,mem_filter,mem_product]
  exact ⟨fun ⟨⟨⟨h,k⟩,eq⟩,left⟩ => ⟨⟨h,left⟩,k,eq.symm.trans left⟩,
    fun ⟨⟨h,left⟩,k,right⟩ => ⟨⟨⟨h,k⟩,left.trans right.symm⟩,left⟩⟩

theorem allm_moment (S : Finset (ℕ×ℕ)) :
    (allmPairs S).card=∑ E∈S.image allmNorm,(S.filter fun z => allmNorm z=E).card^2 := by
  have maps : Set.MapsTo (fun a : (ℕ×ℕ)×(ℕ×ℕ) => allmNorm a.1)
      (↑(allmPairs S)) (↑(S.image allmNorm)) := by
    intro a ha
    exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp ha).1).1
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro E _
  rw [allm_fiber,card_product,pow_two]

theorem allm_image (sub : S⊆(Icc 1 T) ×ˢ (Icc 1 T)) :
    S.card^2≤(S.image allmNorm).card*(49*T^2*(Nat.log 2 T+1)) := by
  have cs := sum_mul_sq_le_sq_mul_sq (S.image allmNorm) (fun _ => (1 : ℕ))
    (fun E => (S.filter fun z => allmNorm z=E).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  rw [←card_eq_sum_card_image,←allm_moment] at cs
  exact cs.trans (Nat.mul_le_mul_left _ (allm_energy sub))

theorem allm_grid (pp : 0<P)
    (box : ∀ z∈S, 0<alcU P X z.1 ∧ alcU P X z.1≤T ∧ 0<alcV P Y z.2 ∧ alcV P Y z.2≤T) :
    S.card^2≤(S.image (alcNorm P X Y)).card*(49*T^2*(Nat.log 2 T+1)) := by
  let f := fun z : ℕ×ℕ => (alcU P X z.1,alcV P Y z.2)
  have inj : Set.InjOn f (↑S) := by
    intro z _ w _ eq
    have u : alcU P X z.1=alcU P X w.1 := congrArg Prod.fst eq
    have v : alcV P Y z.2=alcV P Y w.2 := congrArg Prod.snd eq
    unfold alcU at u
    unfold alcV at v
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left pp (show P*z.1=P*w.1 by omega))
      (Nat.eq_of_mul_eq_mul_left pp (show P*z.2=P*w.2 by omega))
  have sub : S.image f⊆(Icc 1 T) ×ˢ (Icc 1 T) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨u,ut,v,vt⟩ := box z hz
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨u,ut⟩,mem_Icc.mpr ⟨v,vt⟩⟩
  have bound := allm_image sub
  rw [card_image_of_injOn inj,image_image] at bound
  exact bound

#print axioms allm_fiber
#print axioms allm_moment
#print axioms allm_image
#print axioms allm_grid

end FiveSeedForest
