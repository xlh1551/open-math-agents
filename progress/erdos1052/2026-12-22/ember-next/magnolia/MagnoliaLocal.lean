import LaurelAny
import Mathlib.Data.Nat.GCD.BigOperators

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable [Fact p.Prime]

theorem magnolia_two (large : 2<p) : (2 : ZMod p)≠0 := by
  rw [ne_eq,←Nat.cast_two, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) large

theorem magnolia_roots (S : Finset (ZMod p)) (A : ZMod p) (h : ∀x∈S,x*x=A) :
    S.card≤2 := by
  rcases S.eq_empty_or_nonempty with e|⟨y,hy⟩
  · simp [e]
  have sub : S⊆{y,-y} := by
    intro x hx
    have prod : (x-y)*(x+y)=0 := by linear_combination h x hx - h y hy
    simp only [mem_insert,mem_singleton]
    exact (mul_eq_zero.mp prod).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  exact (card_le_card sub).trans (card_insert_le _ _ |>.trans (by simp))

theorem magnolia_local (large : 2<p) (A C : ZMod p) (ne : A≠0)
    (S : Finset (ZMod p)) (good : ∀x∈S,∃z : ZMod p,(x+C-z)*(x+C+z)=A) :
    2*S.card≤p+1 := by
  let z := fun x => if hx : x∈S then (good x hx).choose else 0
  let F := fun x => x+C-z x
  let G := fun x => x+C+z x
  have prod : ∀x∈S,F x*G x=A := by
    intro x hx
    unfold F G z
    rw [dif_pos hx]
    exact (good x hx).choose_spec
  have fn : ∀x∈S,F x≠0 := by
    intro x hx eq
    exact ne (by rw [←prod x hx,eq,zero_mul])
  have gn : ∀x∈S,G x≠0 := by
    intro x hx eq
    exact ne (by rw [←prod x hx,eq,mul_zero])
  have same : ∀x y,F x+G x=F y+G y → x=y := by
    intro x y eq
    apply mul_left_cancel₀ (magnolia_two large)
    unfold F G at eq
    linear_combination eq
  have injF : Set.InjOn F S := by
    intro x hx y hy eq
    have other : G x=G y := by
      apply mul_left_cancel₀ (fn x hx)
      rw [prod x hx,eq,prod y hy]
    exact same x y (by rw [eq,other])
  have injG : Set.InjOn G S := by
    intro x hx y hy eq
    have other : F x=F y := by
      apply mul_right_cancel₀ (gn x hx)
      rw [prod x hx,eq,prod y hy]
    exact same x y (by rw [eq,other])
  have small : (S.image F ∩ S.image G).card≤2 := by
    apply magnolia_roots _ A
    intro r hr
    obtain ⟨left,right⟩ := mem_inter.mp hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp left
    obtain ⟨y,hy,hit⟩ := mem_image.mp right
    have link : G x=F y := by
      apply mul_left_cancel₀ (fn x hx)
      rw [prod x hx,←hit,mul_comm (G y),prod y hy]
    have xy := same x y (by rw [←hit,link,add_comm])
    subst y
    exact (show F x*F x=F x*G x by rw [hit]).trans (prod x hx)
  have sub : S.image F ∪ S.image G ⊆ univ.erase 0 := by
    intro r hr
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    rcases mem_union.mp hr with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact fn x hx
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact gn x hx
  have cap := card_le_card sub
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at cap
  have sum := card_union_add_card_inter (S.image F) (S.image G)
  rw [card_image_iff.mpr injF,card_image_iff.mpr injG] at sum
  omega

#print axioms magnolia_two
#print axioms magnolia_roots
#print axioms magnolia_local

end FiveSeedForest
