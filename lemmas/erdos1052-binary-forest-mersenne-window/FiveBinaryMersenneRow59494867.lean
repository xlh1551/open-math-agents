import FiveBinaryMersenneSieve
namespace FiveSeedForest
open FiveNoFive Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
private def witness : ℕ → ℕ × ℕ
  | 0 => (2,0)
  | 1 => (3,0)
  | 2 => (2,0)
  | 3 => (19,0)
  | 4 => (2,0)
  | 5 => (173,0)
  | 6 => (2,0)
  | 7 => (3,0)
  | 8 => (2,0)
  | 9 => (13,0)
  | 10 => (2,0)
  | 11 => (4513,0)
  | 12 => (2,0)
  | 13 => (3,0)
  | 14 => (2,0)
  | 15 => (7,0)
  | 16 => (2,0)
  | 17 => (5,0)
  | 18 => (2,0)
  | 19 => (3,0)
  | 20 => (2,0)
  | 21 => (107,0)
  | 22 => (2,0)
  | 23 => (277,0)
  | 24 => (2,0)
  | 25 => (3,0)
  | 26 => (2,0)
  | 27 => (5,0)
  | 28 => (2,0)
  | 29 => (7,0)
  | 30 => (2,0)
  | 31 => (3,0)
  | 32 => (2,0)
  | 33 => (757,0)
  | 34 => (2,0)
  | 35 => (13,0)
  | 36 => (2,0)
  | 37 => (3,0)
  | 38 => (2,0)
  | 39 => (0,475959257)
  | 40 => (2,0)
  | 41 => (19,0)
  | 42 => (2,0)
  | 43 => (3,0)
  | 44 => (2,0)
  | 45 => (1129,0)
  | 46 => (2,0)
  | 47 => (5,0)
  | 48 => (2,0)
  | 49 => (3,0)
  | 50 => (2,0)
  | _ => (0,0)
private theorem allChecked : ∀j : Fin 51,leafTest (59494867+1+j.val) (witness j.val).1 (witness j.val).2=true := by decide +kernel

theorem paid59494867 {n c : ℕ} {S : Finset ℕ} (D : Data n S) (lower : 59494867<c)
    (multiple : 59494867∣c) (ca : c∣padicValNat 2 n) (cap : c≤59494867*59494867) :
    ∃s∈S,0<charge (forest (ordinary n S) ((2^c+1)/(2^59494867+1))) s := by
  apply paid_of_window (width:=51) D lower multiple ca cap (by decide) (by decide) (by decide)
  intro v lo hi
  let j : Fin 51:=⟨v-(59494867+1),by omega⟩
  have idn : 59494867+1+j.val=v := by dsimp [j];omega
  have test:=allChecked j
  rw [idn] at test
  exact leafTest_correct (by omega) (by omega) test
end FiveSeedForest
#print axioms FiveSeedForest.paid59494867
