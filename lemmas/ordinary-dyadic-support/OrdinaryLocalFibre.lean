import OrdinaryFibreCardinality
namespace OrdinaryDyadicSupport
open Finset
open OrdinaryDyadicReference.Fixed257CanonicalFibre (descendants)

def localCharge (T : Finset ℕ) := ∑p∈T,(p+1).factorization 257

theorem descendant_closed {P : Finset ℕ} {F p q : ℕ} (pm : p∈descendants P F) (qm : q∈P)
    (rd : q∣p+1) : q∈descendants P F := by
  classical
  obtain ⟨pp,r,rm,rf,path⟩ := mem_filter.mp pm
  exact mem_filter.mpr ⟨qm,r,rm,rf,path.tail ⟨pp,qm,rd⟩⟩

theorem restrict_fibre {P : Finset ℕ} {F : ℕ} (H : Data P (charges P 257)) :
    let T := descendants P F
    Data T (charges T 257) := by
  classical
  let T := descendants P F
  have sub : T⊆P := filter_subset _ _
  constructor
  · exact fun p pm => H.big p (sub pm)
  · intro p pm nc
    have n : p∉charges P 257 := fun cm => nc (mem_filter.mpr ⟨pm,(mem_filter.mp cm).2⟩)
    rcases H.next p (sub pm) n with u|⟨r,rm,rd,rs⟩
    · exact Or.inl u
    · exact Or.inr ⟨r,descendant_closed pm rm rd,rd,rs⟩
  · exact fun p pp q qp r rp => H.unique p (sub pp) q (sub qp) r (sub rp)

theorem local_charge_count (T : Finset ℕ) : (charges T 257).card≤localCharge T := by
  have hz : Nat.Prime 257 := by norm_num
  calc _ = ∑_p∈charges T 257,(1:ℕ) := by simp
       _ ≤ ∑p∈charges T 257,(p+1).factorization 257 :=
         sum_le_sum fun p hp => hz.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp hp).2
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem prime_index_local_cardinality {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (ha : padicValNat 2 n %16=8)
    (pr : l.Prime) (div : l∣padicValNat 2 n/8) (away : l≠257) :
    let T := descendants (ordinary n 257) (primeFactor l)
    8*l < 3+9*((localCharge T+32)*4^T.card+1) := by
  classical
  let T := descendants (ordinary n 257) (primeFactor l)
  exact cardinality_bound (restrict_fibre (F:=primeFactor l) (actual hn sole)) (local_charge_count T)
    (Finset.Subset.refl T) (le_refl (localCharge T)) (actual_fibre_identity hn sole ha pr div away)

#print axioms prime_index_local_cardinality
end OrdinaryDyadicSupport
