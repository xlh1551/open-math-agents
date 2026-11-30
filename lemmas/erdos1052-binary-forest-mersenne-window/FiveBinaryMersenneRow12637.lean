import FiveBinaryMersenneSieve
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
private def witness : ℕ → ℕ × ℕ
  | 0 => (2,0)
  | 1 => (3,0)
  | 2 => (2,0)
  | 3 => (0,783743)
  | 4 => (2,0)
  | 5 => (47,0)
  | 6 => (2,0)
  | 7 => (3,0)
  | 8 => (2,0)
  | 9 => (0,8599961)
  | 10 => (2,0)
  | 11 => (7,0)
  | 12 => (2,0)
  | 13 => (3,0)
  | 14 => (2,0)
  | 15 => (0,2421353999)
  | 16 => (2,0)
  | 17 => (5,0)
  | 18 => (2,0)
  | 19 => (3,0)
  | 20 => (2,0)
  | 21 => (0,2440047569)
  | 22 => (2,0)
  | 23 => (11,0)
  | 24 => (2,0)
  | 25 => (3,0)
  | 26 => (2,0)
  | _ => (0,0)
private theorem allChecked : ∀j : Fin 27,leafTest (12637+1+j.val) (witness j.val).1 (witness j.val).2=true := by decide +kernel

theorem paid12637 {n c : ℕ} {S : Finset ℕ} (D : Data n S) (lower : 12637<c)
    (multiple : 12637∣c) (ca : c∣padicValNat 2 n) (cap : c≤12637*12637) :
    ∃s∈S,0<charge (forest (ordinary n S) ((2^c+1)/(2^12637+1))) s := by
  apply paid_of_window (width:=27) D lower multiple ca cap (by decide) (by decide) (by decide)
  intro v lo hi
  let j : Fin 27:=⟨v-(12637+1),by omega⟩
  have idn : 12637+1+j.val=v := by dsimp [j];omega
  have test:=allChecked j
  rw [idn] at test
  exact leafTest_correct (by omega) (by omega) test
end FiveSeedForest
#print axioms FiveSeedForest.paid12637
