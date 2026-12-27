import AmaryllisFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B M δ N R r u v p : ℕ} {W : Finset (ℕ×ℕ)}

def amyKept (R A : ℕ) : Finset ℕ := (range A).filter fun u => R.Coprime (4*u+3)

theorem amy_inj (odd : Odd R) (div : u/R=v/R)
    (rem : (4*u+3)%R=(4*v+3)%R) : u=v := by
  have four : R.Coprime 4 := (Nat.coprime_two_right.mpr odd).pow_right 2
  have h : u%R=v%R := Nat.ModEq.cancel_left_of_coprime four
    (Nat.ModEq.add_right_cancel' 3 rem)
  have hu := Nat.mod_add_div u R
  rw [div,h,Nat.mod_add_div] at hu
  exact hu.symm

theorem amy_kept (A : ℕ) (rp : 0<R) (odd : Odd R) :
    (amyKept R A).card ≤ (A/R+1)*R.totient := by
  rw [Nat.totient_eq_card_coprime,←card_range (A/R+1),←card_product]
  apply card_le_card_of_injOn (fun u => (u/R,(4*u+3)%R))
  · intro u hu
    obtain ⟨lt,co⟩ := mem_filter.mp hu
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp lt).le)),mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ rp),?_⟩⟩
    change Nat.gcd R ((4*u+3)%R)=1
    rw [Nat.gcd_comm,←Nat.gcd_rec]
    exact co
  intro u _ v _ eq
  exact amy_inj odd (congrArg Prod.fst eq) (congrArg Prod.snd eq)

#print axioms amy_inj
#print axioms amy_kept

end FiveSeedForest
