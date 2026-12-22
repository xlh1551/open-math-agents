import SorrelDivisor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M N H D L R n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}

set_option exponentiation.threshold 20000

theorem sorrel_union (pos : 0<t) (E : Finset ℕ) (cap : E.card^16≤2^8844*t^45) :
    ((range (100*t^2+1)) ∪ E).card^16≤2^8860*t^45 := by
  have first : (100*t^2+1)^16≤2^8844*t^45 := by
    have p : 0<t^2 := by positivity
    apply (Nat.pow_le_pow_left (by omega : 100*t^2+1≤101*t^2) 16).trans
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul (by decide : 101^16≤2^8844) (Nat.pow_le_pow_right pos (by decide))
  have size : ((range (100*t^2+1)) ∪ E).card≤2*max (100*t^2+1) E.card := by
    apply (card_union_le _ _).trans
    rw [card_range]
    omega
  have bound : (max (100*t^2+1) E.card)^16≤2^8844*t^45 := by
    rcases le_total (100*t^2+1) E.card with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  apply (Nat.pow_le_pow_left size 16).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [←mul_assoc,←pow_add]

theorem sorrel_density (pos : 0<t) (large : 2^8860*H^16<t^3) :
    ∃E : Finset ℕ,E⊆range (t^3+1) ∧ E.card^16≤2^8860*t^45 ∧ H*E.card<t^3 ∧
      ∀e : ℕ,e≤t^3 → e∉E → 100*t^2<e ∧
        (IvyInput e → e.Prime → ∀L d c : ℕ,2*L+2≤t^2 →
          1<d → d∣2^e+1 → d<2^e+1 → e<2*c → L*2^c<elmDistance d (2^c)^2) := by
  obtain ⟨E,cap,done⟩ := sorrel_squares pos
  let F := (range (100*t^2+1) ∪ E) ∩ range (t^3+1)
  have size : F.card^16≤2^8860*t^45 :=
    (Nat.pow_le_pow_left (card_le_card inter_subset_left) 16).trans (sorrel_union pos E cap)
  refine ⟨F,inter_subset_right,size,?_,?_⟩
  · apply (Nat.pow_lt_pow_iff_left (by decide : (16:ℕ)≠0)).mp
    rw [mul_pow,←pow_mul]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ size)
    rw [←mul_assoc,mul_comm (H^16)]
    have strict := Nat.mul_lt_mul_of_pos_right large (by positivity : 0<t^45)
    rwa [←pow_add] at strict
  intro e le good
  have outside : e∉range (100*t^2+1) ∪ E := fun h => good (mem_inter.mpr
    ⟨h,mem_range.mpr (by omega)⟩)
  have high : 100*t^2<e := by
    by_contra! bad
    exact outside (mem_union_left _ (mem_range.mpr (by omega)))
  exact ⟨high,fun A ep => done e A ep high (fun h => outside (mem_union_right _ h))⟩

#print axioms sorrel_union
#print axioms sorrel_density

end FiveSeedForest
