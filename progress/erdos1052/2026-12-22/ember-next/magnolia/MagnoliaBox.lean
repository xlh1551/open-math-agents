import MagnoliaCRT

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

noncomputable def magnoliaBox (M m a b : ℕ) : Finset ℕ :=
  (range (M+1)).filter fun q => ∃c u z : ℕ,c%m=a ∧ u%m=b ∧ z^2+4*2^u=4*2^c*q+q^2

noncomputable def magnoliaQ (M m : ℕ) :=
  (range m).biUnion fun a => (range m).biUnion fun b => magnoliaBox M m a b

theorem magnolia_member (pos : 0<m) (cap : q≤M) (link : z^2+4*2^u=4*2^c*q+q^2) :
    q∈magnoliaQ M m :=
  mem_biUnion.mpr ⟨c%m,mem_range.mpr (Nat.mod_lt _ pos),mem_biUnion.mpr
    ⟨u%m,mem_range.mpr (Nat.mod_lt _ pos),mem_filter.mpr
      ⟨mem_range.mpr (by omega),c,u,z,rfl,rfl,link⟩⟩⟩

theorem magnolia_cap (hit : q∈magnoliaQ M m) : q≤M := by
  obtain ⟨a,_,mem⟩ := mem_biUnion.mp hit
  obtain ⟨b,_,mem⟩ := mem_biUnion.mp mem
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp mem).1)

theorem magnolia_box (odd : Odd m) (big : 2^m≤M) (T : Finset ℕ)
    (sub : T⊆(2^m-1:ℕ).primeFactors) (a b : ℕ) :
    3^T.card*(magnoliaBox M m a b).card≤2^T.card*(2*M) := by
  have mp : 0<m := by have := Nat.odd_iff.mp odd;omega
  have sz : 1<(2:ℕ)^m := one_lt_pow₀ (by decide) mp.ne'
  have dv := (Finset.prod_dvd_prod_of_subset T (2^m-1:ℕ).primeFactors
    (fun p => p) sub).trans (Nat.prod_primeFactors_dvd (2^m-1))
  have lim := Nat.le_of_dvd (by omega : 0<2^m-1) dv
  apply magnolia_sieve _ T _ (lim.trans (by omega))
  · intro p hp
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp (sub hp)
    have large : 2<p := by
      have := prime.two_le
      have := dvd_pow_self 2 mp.ne'
      by_contra! h
      rw [show p=2 by omega] at dvd
      omega
    have : Fact p.Prime := ⟨prime⟩
    have root : (2:ZMod p)^m=1 := by
      rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub sz.le,Nat.cast_pow,Nat.cast_two,
        Nat.cast_one,sub_eq_zero] at dvd
      exact dvd
    exact ⟨prime,magnolia_one (a:=a) (b:=b) large odd root _ (fun _ h => (mem_filter.mp h).2)⟩
  intro q hq
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)

theorem magnolia_union (F : ℕ → Finset ℕ) (bound : ∀i : ℕ,A*(F i).card≤B) (m : ℕ) :
    A*((range m).biUnion F).card≤m*B := by
  apply (Nat.mul_le_mul_left A card_biUnion_le).trans
  rw [Finset.mul_sum]
  apply (sum_le_sum (s:=range m) (fun i _ => bound i)).trans
  rw [sum_const,smul_eq_mul,card_range]

theorem magnolia_count (odd : Odd m) (big : 2^m≤M) (T : Finset ℕ)
    (sub : T⊆(2^m-1:ℕ).primeFactors) :
    3^T.card*(magnoliaQ M m).card≤m*(m*(2^T.card*(2*M))) := by
  exact magnolia_union _ (fun a => magnolia_union _ (magnolia_box odd big T sub a) m) m

#print axioms magnolia_member
#print axioms magnolia_cap
#print axioms magnolia_box
#print axioms magnolia_union
#print axioms magnolia_count

end FiveSeedForest
