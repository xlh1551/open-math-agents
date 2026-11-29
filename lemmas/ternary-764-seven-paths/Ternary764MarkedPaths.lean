import Ternary764LocalForest
import Ternary764PrimitiveChild
open Finset
namespace Ternary764

theorem Path.join {S : Finset ℕ} {i j q u r : ℕ} (left : Path S i q u) (right : Path S j u r) :
    Path S (j+i) q r := by
  induction left with
  | nil _ => exact right
  | step qm lt dv _ ih => exact Path.step qm lt dv (ih right)

theorem Path.end_le {S : Finset ℕ} {n q r : ℕ} (p : Path S n q r) : r≤q := by
  induction p with
  | nil _ => exact le_rfl
  | step _ lt _ _ ih => exact ih.trans lt.le

theorem Path.end_lt {S : Finset ℕ} {n q r : ℕ} (p : Path S (n+1) q r) : r<q := by
  cases p with
  | step _ lt _ rest => exact rest.end_le.trans_lt lt

/-- There is a descending path below q visiting n distinct primes 7 modulo 8 above L. -/
def sevenChain (S : Finset ℕ) (L : ℕ) : ℕ → ℕ → Prop
  | 0, q => q∈S
  | n+1, q => ∃ r∈S, L<r ∧ r%8=7 ∧ (∃ i, Path S (i+1) q r) ∧ sevenChain S L n r

theorem repeated_sevens (n L V : ℕ) : ∃ Q : ℕ, ∀ {B k : ℕ} {S : Finset ℕ},
    Completion B k S → ∀ q∈S, Q<q → sevenChain S L n q ∨
    ∃ r∈S, L<r ∧ 2^V∣r+1 ∧ ∃ j, Path S j q r := by
  induction n with
  | zero => exact ⟨0,fun _ _ qm _ => Or.inl qm⟩
  | succ n ih =>
    obtain ⟨A,tail⟩ := ih
    obtain ⟨D,seven⟩ := local_seven (max A L)
    refine ⟨max L (2^V*3^764*4^D),?_⟩
    intro B k S H q qm above
    have mass : 2^V*3^764*4^D < q+1 := Nat.lt_succ_of_lt ((le_max_right ..).trans_lt above)
    rcases next_or_twos H qm mass with dy|⟨u,um,_,big,uq,ud⟩
    · exact Or.inr ⟨q,qm,(le_max_left ..).trans_lt above,dy,0,Path.nil qm⟩
    obtain ⟨r,rm,huge,res,j,p⟩ := seven H u um big
    have path := Path.step qm uq ud p
    rcases tail H r rm ((le_max_left ..).trans_lt huge) with chain|⟨s,sm,gt,dy,i,rest⟩
    · exact Or.inl ⟨r,rm,(le_max_right ..).trans_lt huge,res,⟨j,path⟩,chain⟩
    · exact Or.inr ⟨s,sm,gt,dy,_,path.join rest⟩

/-- Both alternatives are forced inside the changing quotient's descendants,
starting at a child of linear size in the binary exponent. -/
theorem quotient_seven_chain (n L V t : ℕ) : ∃ P : ℕ, ∀ d k : ℕ, Odd d → P<d →
    ∀ S : Finset ℕ, Completion (binarySeed t d) k S →
      ∃ q∈S, q∣binarySeed t d / binarySeed t 1 ∧ ¬q∣binarySeed t 1 ∧
      ∃ u∈S, u∣q+1 ∧ u<q ∧ 8*2^t*d<4*u ∧
      (sevenChain S L n u ∨ ∃ r∈S, L<r ∧ 2^V∣r+1 ∧ ∃ j, Path S j u r) := by
  obtain ⟨Q,localResult⟩ := repeated_sevens n L V
  obtain ⟨P,roots⟩ := primitive_child 1 t
  refine ⟨max P (4*Q),?_⟩
  intro d k odd above S H
  obtain ⟨q,qm,u,um,_,_,mass,uq,qd,fixed,ud,_,_⟩ := roots d k odd ((le_max_left ..).trans_lt above) S H
  have mass' : 8*2^t*d<4*u := by simpa only [mul_one] using mass
  have bound := (le_max_right ..).trans_lt above
  have base : d≤8*2^t*d := Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨q,qm,qd,fixed,u,um,ud,uq,mass',localResult H u um (by omega)⟩

end Ternary764
