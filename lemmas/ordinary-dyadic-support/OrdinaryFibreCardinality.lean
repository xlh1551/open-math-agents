import OrdinaryFibreExtension
namespace OrdinaryDyadicSupport
open Finset
open OrdinaryDyadicReference.Fixed257CanonicalFibre (descendants)

def stage (E i : ℕ) := (E+32)*4^i

private theorem stage_large (E i : ℕ) : 32≤stage E i ∧ E≤stage E i := by
  have pos : 0<4^i := by positivity
  have grow : E+32≤stage E i := by
    change _ ≤ (E+32)*4^i
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (E+32) (show 1≤4^i by omega)
  omega

private theorem step_size {L : ℕ} (large : 32≤L) : 2^(cutoff L)+2≤257^(3*L) := by
  have c : 1≤cutoff L := by unfold cutoff;omega
  have two := Nat.pow_le_pow_right (by decide : 0<2) c
  have add : 2^(cutoff L)+2≤2^(cutoff L+1) := by rw [pow_succ];simp only [pow_one] at two;omega
  have j : cutoff L+1≤8*(3*L) := by unfold cutoff;omega
  calc _ ≤ _ := add
       _ ≤ 2^(8*(3*L)) := Nat.pow_le_pow_right (by decide) j
       _ ≤ _ := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide : 2^8≤257) _

/-- Select any number of distinct ordinary vertices, keeping the product of
their shifted numerators controlled through the iteration. -/
theorem grow_prefix {P C T : Finset ℕ} (H : Data P C) {E k h v : ℕ}
    (ce : C.card≤E) (tP : T⊆P) (ve : v≤E)
    (identity : ((2:ℚ)^k+1)*(∏p∈T,(1+1/(p:ℚ)))=2^h*257^(v+1))
    (s : ℕ) (growth : ∀i<s,denominator (stage E i)≤2^k) :
    ∃S⊆T, S.card=s ∧ 257^(v+1)*(∏p∈S,(p+1))≤257^(stage E s+1) := by
  classical
  induction s with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_⟩
    simp only [prod_empty,mul_one]
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (ve.trans (stage_large E 0).2))
  | succ i ih =>
    obtain ⟨S,st,count,bu⟩ := ih (fun j hj => growth j (by omega))
    obtain ⟨p,pm,small⟩ := extend_prefix H (ce.trans (stage_large E i).2) tP st bu (growth i (by omega)) identity
    obtain ⟨pt,ps⟩ := mem_sdiff.mp pm
    refine ⟨insert p S,insert_subset pt st,by rw [card_insert_of_notMem ps,count],?_⟩
    rw [prod_insert ps]
    have pBound := (Nat.succ_le_succ small).trans (step_size (stage_large E i).1)
    have mult := Nat.mul_le_mul bu pBound
    have successor : stage E (i+1)=4*stage E i := by unfold stage;rw [pow_succ];ring
    rw [←pow_add] at mult
    rw [successor,show 4*stage E i+1=(stage E i+1)+3*stage E i by omega]
    simpa only [Nat.succ_eq_add_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using mult

/-- A prime-index fibre of bounded cardinality has bounded binary exponent.
This does not assume any bound on the number or size of its individual children. -/
theorem cardinality_bound {P C T : Finset ℕ} (H : Data P C) {E k h v : ℕ}
    (ce : C.card≤E) (tP : T⊆P) (ve : v≤E)
    (identity : ((2:ℚ)^k+1)*(∏p∈T,(1+1/(p:ℚ)))=2^h*257^(v+1)) :
    k < 3+9*(stage E T.card+1) := by
  by_contra! big
  have grow (i : ℕ) (hi : i<T.card+1) : denominator (stage E i)≤2^k := by
    have ord : stage E i≤stage E T.card := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have ex : 3+9*(stage E i+1)≤k := by omega
    calc denominator (stage E i) ≤ 2^3*(2^9)^(stage E i+1) := by
           unfold denominator
           exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by decide) _)
         _ = 2^(3+9*(stage E i+1)) := by rw [pow_add 2 3 (9*(stage E i+1)),pow_mul 2 9]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) ex
  obtain ⟨S,st,count,_⟩ := grow_prefix H ce tP ve identity (T.card+1) grow
  have lim := card_le_card st
  omega

theorem prime_index_cardinality {n l E : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (eE : n.factorization 257≤E) (pr : l.Prime) (div : l∣padicValNat 2 n/8) (away : l≠257) :
    8*l < 3+9*((E+32)*4^(descendants (ordinary n 257) (primeFactor l)).card+1) := by
  classical
  let T := descendants (ordinary n 257) (primeFactor l)
  have sub : T⊆ordinary n 257 := filter_subset _ _
  have ce := (charge_count hn sole (by norm_num : Nat.Prime 257) (by decide)).trans eE
  have ve := (valuation_capacity hn sole (by norm_num : Nat.Prime 257) (by decide) sub).trans eE
  exact cardinality_bound (actual hn sole) ce sub ve (actual_fibre_identity hn sole ha pr div away)

#print axioms grow_prefix
#print axioms prime_index_cardinality
end OrdinaryDyadicSupport
