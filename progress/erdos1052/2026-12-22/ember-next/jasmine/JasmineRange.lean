import JasmineSteps

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem jasmine_range {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    ((e%16=1 ∧ e<2^45) ∨ (e%16=3 ∧ e<2^19) ∨ (e%16=5 ∧ e<2^33) ∨ (e%16=7 ∧ e<2^19) ∨
     (e%16=9 ∧ e<2^21) ∨ (e%16=11 ∧ e<2^39) ∨ (e%16=13 ∧ e<2^25) ∨ (e%16=15 ∧ e<2^27) ∨
     (e%16=3 ∧ e%240≠163 ∧ e%240≠211 ∧ e<2^31)) →
      4*bayHeight d+Nat.log 2 e≤e+15 := by
  intro e hit
  apply jasmine_cutoff D free
  change e<2^(max 19 (jasmineFirst e+12))
  unfold jasmineFirst
  dsimp only
  rcases hit with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,x,y,b⟩
  · rw [a]
    norm_num
    exact b
  · exact b.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  · rw [a]
    norm_num
    exact b
  · rw [a]
    norm_num
    exact b
  · rw [a]
    norm_num
    exact b
  · rw [a]
    norm_num
    exact b
  · rw [a]
    norm_num
    exact b
  · rw [a]
    norm_num
    exact b
  rw [a]
  norm_num [x,y]
  exact b

theorem jasmine_frontier {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (small : padicValNat 2 n<2^21) :
    let e := padicValNat 2 n
    let h := bayHeight d
    (e+1=4*h ∧ (e%240=163 ∨ e%240=211) ∧ h%12=5) ∨
    (e=4*h+3 ∧ e%48=7 ∧ h%12=1) := by
  intro e h
  have low := fern_candidate D free
  have res : e%6=1 := D.residue
  have cap := (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : e≠0)).mpr
    (show e<2^21 from small)
  obtain ⟨par,three,bound,_,_,_,_,seven⟩ := jasmine_failure D free bad
  change e+4-4*h+12≤Nat.log 2 e at bound
  change 4*h≤e+1 at low
  change (e+4-4*h)%3≠2 at three
  change e+4-4*h=7 → h%12=1 at seven
  by_cases edge : e+1=4*h
  · have phase := (((iris_candidate D free).resolve_left (Nat.not_le.mpr bad)).2.2.2.2.2.2 edge).2.2
    exact Or.inl ⟨edge,phase.2,by have : h%60=41 ∨ h%60=53 := phase.1;omega⟩
  have odds : e+4-4*h=3 ∨ e+4-4*h=5 ∨ e+4-4*h=7 := by omega
  have eq : e+4-4*h=7 := by omega
  have := seven eq
  right
  omega

#print axioms jasmine_range
#print axioms jasmine_frontier

end FiveSeedForest
