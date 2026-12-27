import AlchemillaBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

-- The quotient determines an index inside a fixed residue class.
theorem alc_hits {J p : ℕ} (f : ℕ → ℕ)
    (cong : ∀ i∈Icc 1 J, ∀ j∈Icc 1 J, p∣f i → p∣f j → i ≡ j [MOD p])
    (_pos : 0<p) : ((Icc 1 J).filter fun i => p∣f i).card≤J/p+1 := by
  calc
    _ ≤ (range (J/p+1)).card := by
      apply card_le_card_of_injOn (fun i : ℕ => i/p)
      · intro i hi
        have top := (mem_Icc.mp (mem_filter.mp hi).1).2
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right top))
      · intro i hi j hj same
        obtain ⟨hiI,hiD⟩ := mem_filter.mp hi
        obtain ⟨hjI,hjD⟩ := mem_filter.mp hj
        exact (Nat.modEq_iff_eq_of_div_eq same).mp (cong i hiI j hjI hiD hjD)
    _ = J/p+1 := card_range _

theorem alc_small {P X Y J p : ℕ} (pp : p.Prime) (nd : ¬p∣8*P) (le : p≤J) :
    p^2*(alcBad P X Y J p).card≤4*J^2 := by
  let u := ((Icc 1 J).filter fun i => p∣alcU P X i).card
  let v := ((Icc 1 J).filter fun j => p∣alcV P Y j).card
  have ub : u≤J/p+1 :=
    alc_hits (alcU P X) (fun _ _ _ _ hi hj => alc_u_eq pp nd hi hj) pp.pos
  have vb : v≤J/p+1 :=
    alc_hits (alcV P Y) (fun _ _ _ _ hi hj => alc_v_eq pp nd hi hj) pp.pos
  have scale : p*(J/p+1)≤2*J := by
    rw [mul_add,mul_one]
    have bound := Nat.mul_div_le J p
    omega
  rw [alcBad, filter_product (fun i => p∣alcU P X i) (fun j => p∣alcV P Y j), card_product]
  change p^2*(u*v)≤4*J^2
  calc
    _ = (p*u)*(p*v) := by ring
    _ ≤ (p*(J/p+1))*(p*(J/p+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ub) (Nat.mul_le_mul_left _ vb)
    _ ≤ (2*J)*(2*J) := Nat.mul_le_mul scale scale
    _ = _ := by ring

#print axioms alc_hits
#print axioms alc_small

end FiveSeedForest
