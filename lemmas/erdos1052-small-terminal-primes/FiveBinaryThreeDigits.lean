import FiveBinaryMobiusDigits
namespace FiveSeedForest
open FiveNoFive Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
set_option maxHeartbeats 2000000

def signs : Finset ℤ := {0,1,-1}
def compatible (a b c : ℤ) : Prop :=
  (a=0 ∧ (b=0 ∨ c=0)) ∨ (a≠0 ∧ (b=0 ∨ b= -a) ∧ (c=0 ∨ c= -a))
instance (a b c : ℤ) : Decidable (compatible a b c) := by unfold compatible;infer_instance

def signedCenters : Finset ℚ :=
  signs.biUnion (fun a => signs.biUnion (fun b => (signs.filter (compatible a b)).image
    (fun c => correction 1 ^ a * (correction 7 ^ b * correction 13 ^ c))))

theorem signed_center_window {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) :
    ∃C∈signedCenters,(262143/262144:ℚ)*C≤normalizedBlock d ∧
       (262143/262144:ℚ)*normalizedBlock d≤C := by
  classical
  let a:=digit d 1
  let b:=digit d 7
  let c:=digit d 13
  have legitimate : compatible a b c := by
    by_cases sf : Squarefree d
    · have nz:=moebius_ne_zero_iff_squarefree.mpr sf
      have az : a=μ d := digit_one d
      apply Or.inr
      rw [az]
      exact ⟨nz,squarefree_prime_digit sf (by decide : Nat.Prime 7),
        squarefree_prime_digit sf (by decide : Nat.Prime 13)⟩
    · have az : μ d=0 := by by_contra h;exact sf (moebius_ne_zero_iff_squarefree.mp h)
      exact Or.inl ⟨(digit_one d).trans az,nonsquarefree_prime_digits (by omega : 0<d) sf
        (by decide : Nat.Prime 7) (by decide : Nat.Prime 13) (by decide)⟩
  let C:=correction 1^a*(correction 7^b*correction 13^c)
  have cm : C∈signedCenters := mem_biUnion.mpr ⟨a,digit_sign d 1,mem_biUnion.mpr ⟨b,
    digit_sign d 7,mem_image.mpr ⟨c,mem_filter.mpr ⟨digit_sign d 13,legitimate⟩,rfl⟩⟩⟩
  have res:=D.residue
  have odd:=(Nat.odd_iff.mpr (by omega : padicValNat 2 n%2=1)).of_dvd_nat ids
  let U : Finset ℕ:={1,7,13}
  have cover (i : ℕ) (im : i∈d.divisors) (lt : i<19) : i∈U := by
    have rem:=index_residue_six D i ((Nat.dvd_of_mem_divisors im).trans ids)
    simp only [U,mem_insert,mem_singleton]
    omega
  have win:=digit_center_window odd U cover
  have eq : (∏i∈U,correction i^digit d i)=C := by
    simp only [U,prod_insert (by decide : 1∉({7,13}:Finset ℕ)),
      prod_insert (by decide : 7∉({13}:Finset ℕ)),prod_singleton,C,a,b,c]
  rw [eq] at win
  have exactA : (1:ℚ)-2*(1/2:ℚ)^19=262143/262144 := by norm_num
  rw [exactA] at win
  exact ⟨C,cm,win⟩
end FiveSeedForest
#print axioms FiveSeedForest.signed_center_window
