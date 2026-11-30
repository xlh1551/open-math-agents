import FiveBinaryMersenneSieve
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
private def witness : ℕ → ℕ × ℕ
  | 0 => (2,0)
  | 1 => (3,0)
  | 2 => (2,0)
  | 3 => (0,15218412863)
  | 4 => (2,0)
  | 5 => (0,61220617)
  | 6 => (2,0)
  | 7 => (3,0)
  | 8 => (2,0)
  | 9 => (7,0)
  | 10 => (2,0)
  | 11 => (5,0)
  | 12 => (2,0)
  | 13 => (3,0)
  | 14 => (2,0)
  | 15 => (29,0)
  | 16 => (2,0)
  | 17 => (0,25508711)
  | 18 => (2,0)
  | 19 => (3,0)
  | 20 => (2,0)
  | 21 => (5,0)
  | 22 => (2,0)
  | 23 => (7,0)
  | 24 => (2,0)
  | 25 => (3,0)
  | 26 => (2,0)
  | 27 => (193,0)
  | 28 => (2,0)
  | 29 => (19,0)
  | 30 => (2,0)
  | 31 => (3,0)
  | 32 => (2,0)
  | 33 => (0,223906657313)
  | 34 => (2,0)
  | 35 => (11,0)
  | 36 => (2,0)
  | 37 => (3,0)
  | 38 => (2,0)
  | 39 => (277,0)
  | 40 => (2,0)
  | 41 => (5,0)
  | _ => (0,0)
private theorem allChecked : ∀j : Fin 42,leafTest (2550853+1+j.val) (witness j.val).1 (witness j.val).2=true := by decide +kernel

theorem paid2550853 {n c : ℕ} {S : Finset ℕ} (D : Data n S) (lower : 2550853<c)
    (multiple : 2550853∣c) (ca : c∣padicValNat 2 n) (cap : c≤2550853*2550853) :
    ∃s∈S,0<charge (forest (ordinary n S) ((2^c+1)/(2^2550853+1))) s := by
  apply paid_of_window (width:=42) D lower multiple ca cap (by decide) (by decide) (by decide)
  intro v lo hi
  let j : Fin 42:=⟨v-(2550853+1),by omega⟩
  have idn : 2550853+1+j.val=v := by dsimp [j];omega
  have test:=allChecked j
  rw [idn] at test
  exact leafTest_correct (by omega) (by omega) test
end FiveSeedForest
#print axioms FiveSeedForest.paid2550853
