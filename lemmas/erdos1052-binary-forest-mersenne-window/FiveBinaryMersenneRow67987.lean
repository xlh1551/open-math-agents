import FiveBinaryMersenneSieve
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
private def witness : ℕ → ℕ × ℕ
  | 0 => (2,0)
  | 1 => (3,0)
  | 2 => (2,0)
  | 3 => (7,0)
  | 4 => (2,0)
  | 5 => (0,9983105813543)
  | 6 => (2,0)
  | 7 => (3,0)
  | 8 => (2,0)
  | 9 => (97,0)
  | 10 => (2,0)
  | 11 => (53,0)
  | 12 => (2,0)
  | 13 => (3,0)
  | 14 => (2,0)
  | 15 => (13,0)
  | 16 => (2,0)
  | 17 => (5,0)
  | 18 => (2,0)
  | 19 => (3,0)
  | 20 => (2,0)
  | 21 => (47,0)
  | 22 => (2,0)
  | 23 => (23,0)
  | 24 => (2,0)
  | 25 => (3,0)
  | 26 => (2,0)
  | 27 => (5,0)
  | 28 => (2,0)
  | 29 => (17,0)
  | 30 => (2,0)
  | 31 => (3,0)
  | _ => (0,0)
private theorem allChecked : ∀j : Fin 32,leafTest (67987+1+j.val) (witness j.val).1 (witness j.val).2=true := by decide +kernel

theorem paid67987 {n c : ℕ} {S : Finset ℕ} (D : Data n S) (lower : 67987<c)
    (multiple : 67987∣c) (ca : c∣padicValNat 2 n) (cap : c≤67987*67987) :
    ∃s∈S,0<charge (forest (ordinary n S) ((2^c+1)/(2^67987+1))) s := by
  apply paid_of_window (width:=32) D lower multiple ca cap (by decide) (by decide) (by decide)
  intro v lo hi
  let j : Fin 32:=⟨v-(67987+1),by omega⟩
  have idn : 67987+1+j.val=v := by dsimp [j];omega
  have test:=allChecked j
  rw [idn] at test
  exact leafTest_correct (by omega) (by omega) test
end FiveSeedForest
#print axioms FiveSeedForest.paid67987
