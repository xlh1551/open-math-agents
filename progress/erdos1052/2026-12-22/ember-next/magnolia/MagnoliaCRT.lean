import MagnoliaResidue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem magnolia_crt (S : Finset ℕ) (cop : Nat.Coprime a b) :
    (magnoliaRes S (a*b)).card≤(magnoliaRes S a).card*(magnoliaRes S b).card := by
  let F := ZMod.castHom (dvd_mul_right a b) (ZMod a)
  let G := ZMod.castHom (dvd_mul_left b a) (ZMod b)
  rw [←card_product]
  apply card_le_card_of_injOn (fun x => (F x,G x))
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    simp only [map_natCast,mem_coe,mem_product]
    exact ⟨mem_image.mpr ⟨n,hn,rfl⟩,mem_image.mpr ⟨n,hn,rfl⟩⟩
  intro x hx y hy eq
  obtain ⟨r,_,rfl⟩ := mem_image.mp hx
  obtain ⟨s,_,rfl⟩ := mem_image.mp hy
  simp only [Prod.mk.injEq,map_natCast,ZMod.natCast_eq_natCast_iff] at eq ⊢
  exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp eq

theorem magnolia_product (S T : Finset ℕ)
    (hyp : ∀p∈T,p.Prime ∧ 3*(magnoliaRes S p).card≤2*p) :
    3^T.card*(magnoliaRes S (∏p∈T,p)).card≤2^T.card*(∏p∈T,p) := by
  induction T using Finset.induction_on with
  | empty =>
    have le : (magnoliaRes S 1).card≤1 := by
      apply card_le_one.mpr
      intro x _ y _
      exact Subsingleton.elim _ _
    simpa using le
  | @insert p T hp ih =>
    obtain ⟨prime,cap⟩ := hyp p (mem_insert_self _ _)
    have tail := fun q hq => hyp q (mem_insert_of_mem hq)
    have cp : Nat.Coprime p (∏q∈T,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes prime (tail q hq).1).mpr (by rintro rfl;contradiction)
    rw [card_insert_of_notMem hp,prod_insert hp,pow_succ,pow_succ]
    apply (Nat.mul_le_mul_left _ (magnolia_crt S cp)).trans
    calc
      _ = (3*(magnoliaRes S p).card)*(3^T.card*(magnoliaRes S (∏q∈T,q)).card) := by ring
      _ ≤ (2*p)*(2^T.card*(∏q∈T,q)) := Nat.mul_le_mul cap (ih tail)
      _ = _ := by ring

theorem magnolia_lift (S : Finset ℕ) (hi : ∀q∈S,q≤M) (_pos : 0<N) :
    S.card≤(magnoliaRes S N).card*(M/N+1) := by
  rw [←card_range (M/N+1),←card_product]
  apply card_le_card_of_injOn (fun q : ℕ => ((q:ZMod N),q/N))
  · intro q hq
    exact mem_product.mpr ⟨mem_image.mpr ⟨q,hq,rfl⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hi q hq)))⟩
  intro r _ s _ eq
  simp only [Prod.mk.injEq,ZMod.natCast_eq_natCast_iff'] at eq
  calc
    r = r%N+N*(r/N) := (Nat.mod_add_div _ _).symm
    _ = s := by rw [eq.1,eq.2,Nat.mod_add_div]

theorem magnolia_sieve (S T : Finset ℕ) (hi : ∀q∈S,q≤M) (le : (∏p∈T,p)≤M)
    (hyp : ∀p∈T,p.Prime ∧ 3*(magnoliaRes S p).card≤2*p) :
    3^T.card*S.card≤2^T.card*(2*M) := by
  let N := ∏p∈T,p
  have pos : 0<N := prod_pos fun p hp => (hyp p hp).1.pos
  apply (Nat.mul_le_mul_left _ (magnolia_lift S hi pos)).trans
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_right _ (magnolia_product S T hyp)).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  change N*(M/N+1)≤2*M
  rw [mul_add,mul_one]
  have := Nat.mul_div_le M N
  change N≤M at le
  omega

#print axioms magnolia_crt
#print axioms magnolia_product
#print axioms magnolia_lift
#print axioms magnolia_sieve

end FiveSeedForest
