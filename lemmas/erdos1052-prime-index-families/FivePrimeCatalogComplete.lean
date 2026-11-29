import FivePrimeShiftResidue
import FiveGeneralPrimeFamily
import FivePrimeComplements
import FiveSparseFinalRows
namespace FivePrimeComplements
open FiveNoFive FivePrimeComplementRule FiveBothOrders FermatSquarefree
set_option maxRecDepth 34000
set_option maxHeartbeats 24000000
private theorem batchPrime3547 : Nat.Prime 3547 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,1),(3,2),(197,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime21283 : Nat.Prime 21283 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=15) (fs:=[(2,1),(3,1),(3547,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime3547
private theorem batchPrime1409 : Nat.Prime 1409 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,7),(11,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime160627 : Nat.Prime 160627 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=18) (fs:=[(2,1),(3,1),(19,1),(1409,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1409
private theorem batchPrime515089 : Nat.Prime 515089 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=19) (fs:=[(2,4),(3,2),(7,2),(73,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime7321 : Nat.Prime 7321 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=13) (fs:=[(2,3),(3,1),(5,1),(61,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime746743 : Nat.Prime 746743 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=20) (fs:=[(2,1),(3,1),(17,1),(7321,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime7321
private theorem batchPrime963763 : Nat.Prime 963763 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=20) (fs:=[(2,1),(3,1),(160627,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime160627
private theorem batchPrime7873 : Nat.Prime 7873 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=13) (fs:=[(2,6),(3,1),(41,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime2550853 : Nat.Prime 2550853 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=22) (fs:=[(2,2),(3,4),(7873,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime7873
private theorem batchPrime32573 : Nat.Prime 32573 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=15) (fs:=[(2,2),(17,1),(479,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime3127009 : Nat.Prime 3127009 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=22) (fs:=[(2,5),(3,1),(32573,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime32573
private theorem batchPrime3730777 : Nat.Prime 3730777 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=22) (fs:=[(2,3),(3,1),(7,1),(53,1),(419,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime23087 : Nat.Prime 23087 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=15) (fs:=[(2,1),(7,1),(17,1),(97,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime6094969 : Nat.Prime 6094969 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=23) (fs:=[(2,3),(3,1),(11,1),(23087,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime23087
private theorem batchPrime1377533 : Nat.Prime 1377533 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=21) (fs:=[(2,2),(13,1),(59,1),(449,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime8265199 : Nat.Prime 8265199 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=23) (fs:=[(2,1),(3,1),(1377533,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1377533
private theorem batchPrime6679 : Nat.Prime 6679 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=13) (fs:=[(2,1),(3,2),(7,1),(53,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime26717 : Nat.Prime 26717 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=15) (fs:=[(2,2),(6679,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime6679
private theorem batchPrime3045739 : Nat.Prime 3045739 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=22) (fs:=[(2,1),(3,1),(19,1),(26717,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime26717
private theorem batchPrime12182957 : Nat.Prime 12182957 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=24) (fs:=[(2,2),(3045739,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime3045739
private theorem batchPrime35227 : Nat.Prime 35227 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=16) (fs:=[(2,1),(3,2),(19,1),(103,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime140909 : Nat.Prime 140909 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=18) (fs:=[(2,2),(35227,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime35227
private theorem batchPrime19445443 : Nat.Prime 19445443 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=25) (fs:=[(2,1),(3,1),(23,1),(140909,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime140909
private theorem batchPrime22402291 : Nat.Prime 22402291 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=25) (fs:=[(2,1),(3,1),(5,1),(746743,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime746743
private theorem batchPrime56286163 : Nat.Prime 56286163 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=26) (fs:=[(2,1),(3,2),(3127009,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime3127009
private theorem batchPrime1249 : Nat.Prime 1249 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=11) (fs:=[(2,5),(3,1),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime59494867 : Nat.Prime 59494867 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=26) (fs:=[(2,1),(3,1),(17,1),(467,1),(1249,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1249
private theorem batchPrime67153987 : Nat.Prime 67153987 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=27) (fs:=[(2,1),(3,2),(3730777,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime3730777
private theorem batchPrime1223 : Nat.Prime 1223 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=11) (fs:=[(2,1),(13,1),(47,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime103443787 : Nat.Prime 103443787 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=27) (fs:=[(2,1),(3,2),(37,1),(127,1),(1223,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1223
private theorem batchPrime64453 : Nat.Prime 64453 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=16) (fs:=[(2,2),(3,1),(41,1),(131,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime145792687 : Nat.Prime 145792687 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=28) (fs:=[(2,1),(3,1),(13,1),(29,1),(64453,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime64453
private theorem batchPrime41887 : Nat.Prime 41887 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,1),(3,2),(13,1),(179,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime166626487 : Nat.Prime 166626487 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=28) (fs:=[(2,1),(3,2),(13,1),(17,1),(41887,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime41887
private theorem batchPrime247955971 : Nat.Prime 247955971 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=28) (fs:=[(2,1),(3,1),(5,1),(8265199,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime8265199
private theorem batchPrime356969203 : Nat.Prime 356969203 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=29) (fs:=[(2,1),(3,1),(59494867,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime59494867
private theorem batchPrime413238187 : Nat.Prime 413238187 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,4),(2550853,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2550853
private theorem batchPrime466690633 : Nat.Prime 466690633 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=29) (fs:=[(2,3),(3,1),(19445443,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime19445443
private theorem batchPrime620662723 : Nat.Prime 620662723 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=30) (fs:=[(2,1),(3,1),(103443787,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime103443787
private theorem batchPrime692279617 : Nat.Prime 692279617 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=30) (fs:=[(2,6),(3,1),(7,1),(515089,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime515089
private theorem batchPrime874756123 : Nat.Prime 874756123 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=30) (fs:=[(2,1),(3,1),(145792687,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime145792687
private theorem batchPrime999758923 : Nat.Prime 999758923 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=30) (fs:=[(2,1),(3,1),(166626487,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime166626487
private theorem direct3547 {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pa : 3547∣padicValNat 2 n) : 2≤(large (block 3547).primeFactors billionThreshold).card := by
  exact local_pair_below D batchPrime3547 pa (by decide) (by decide)
private theorem direct515089 {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pa : 515089∣padicValNat 2 n) : 2≤(large (block 515089).primeFactors billionThreshold).card := by
  apply two_of_no_product (q:=692279617) D big h13 batchPrime515089 (by decide) pa batchPrime692279617 (by decide) (by decide) (by decide +kernel)
  intro R om high eq
  apply no_shift_residue D batchPrime515089 (by decide) (by decide) om high eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · have power : (2:ZMod 11)^515089=(6:ℕ) := modular_residue (fuel:=19) (by decide) (by decide +kernel)
    rw [power]
    decide +kernel
  · have power : (2:ZMod 17)^515089=(2:ℕ) := modular_residue (fuel:=19) (by decide) (by decide +kernel)
    rw [power]
    decide +kernel
  · have power : (2:ZMod 41)^515089=(20:ℕ) := modular_residue (fuel:=19) (by decide) (by decide +kernel)
    rw [power]
    decide +kernel
  · have power : (2:ZMod 53)^515089=(45:ℕ) := modular_residue (fuel:=19) (by decide) (by decide +kernel)
    rw [power]
    decide +kernel
private theorem direct3127009 {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pa : 3127009∣padicValNat 2 n) : 2≤(large (block 3127009).primeFactors billionThreshold).card := by
  apply two_of_no_product (q:=56286163) D big h13 batchPrime3127009 (by decide) pa batchPrime56286163 (by decide) (by decide) (by decide +kernel)
  intro R om high eq
  have power : (2:ZMod 6094969)^3127009=(1800642:ℕ) := modular_residue (fuel:=22) (by decide) (by decide +kernel)
  have dv := successor_divisor (l:=6094969) batchPrime3127009 (by decide) batchPrime6094969 eq (by decide +kernel) (by rw [power];decide +kernel)
  exact successor_absent D big h13 om batchPrime6094969 (by decide) (by decide) (by decide) (by decide +kernel) dv
private theorem direct19445443 {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pa : 19445443∣padicValNat 2 n) : 2≤(large (block 19445443).primeFactors billionThreshold).card := by
  apply two_of_no_product (q:=466690633) D big h13 batchPrime19445443 (by decide) pa batchPrime466690633 (by decide) (by decide) (by decide +kernel)
  intro R om high eq
  apply no_shift_residue D batchPrime19445443 (by decide) (by decide) om high eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · have power : (2:ZMod 11)^19445443=(8:ℕ) := modular_residue (fuel:=25) (by decide) (by decide +kernel)
    rw [power]
    decide +kernel
  · have power : (2:ZMod 17)^19445443=(8:ℕ) := modular_residue (fuel:=25) (by decide) (by decide +kernel)
    rw [power]
    decide +kernel
  · have power : (2:ZMod 41)^19445443=(8:ℕ) := modular_residue (fuel:=25) (by decide) (by decide +kernel)
    rw [power]
    decide +kernel
  · have power : (2:ZMod 53)^19445443=(50:ℕ) := modular_residue (fuel:=25) (by decide) (by decide +kernel)
    rw [power]
    decide +kernel
private theorem direct145792687 {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pa : 145792687∣padicValNat 2 n) : 2≤(large (block 145792687).primeFactors billionThreshold).card := by
  apply two_of_no_product (q:=874756123) D big h13 batchPrime145792687 (by decide) pa batchPrime874756123 (by decide) (by decide) (by decide +kernel)
  intro R om high eq
  have power : (2:ZMod 12182957)^145792687=(7250342:ℕ) := modular_residue (fuel:=28) (by decide) (by decide +kernel)
  have dv := successor_divisor (l:=12182957) batchPrime145792687 (by decide) batchPrime12182957 eq (by decide +kernel) (by rw [power];decide +kernel)
  exact successor_absent D big h13 om batchPrime12182957 (by decide) (by decide) (by decide) (by decide +kernel) dv
def directIndices := certified ++ [3547, 515089, 3127009, 19445443, 145792687]
theorem direct {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pa : p∣padicValNat 2 n) (mem : p∈directIndices) :
    2≤(large (block p).primeFactors billionThreshold).card := by
  rcases List.mem_append.mp mem with h|rest
  · exact two_large D big h13 pa h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
  rcases rest with rfl|rfl|rfl|rfl|rfl
  · exact direct3547 D big h13 pa
  · exact direct515089 D big h13 pa
  · exact direct3127009 D big h13 pa
  · exact direct19445443 D big h13 pa
  · exact direct145792687 D big h13 pa
def leftover : List ℕ := [160627, 746743, 2550853, 3730777, 8265199, 59494867, 103443787, 166626487]
private theorem rem_cubes {p q R : ℕ} (eq : 3*q*R=2^p+1) (qp : 0<q) (h : p<2^28)
    (cert : ([2,11,17,19,41,53,79]:List ℕ).all (fun s => FiveSparseKeys.shiftResidue p q (s^3) != 0)=true) :
    ∀s∈([2,11,17,19,41,53,79]:List ℕ), ¬s^3∣R+1 := by
  intro s sm dv
  have cv : FiveSparseKeys.shiftResidue p q (s^3)=0 ↔ s^3∣R+1 := by
    dsimp only [FiveSparseKeys.shiftResidue]
    rw [FermatIndexClosure.power_eq h,Nat.add_assoc,Nat.mod_add_mod,←Nat.add_assoc,←eq,←Nat.mul_add_one,←Nat.dvd_iff_mod_eq_zero]
    exact Nat.mul_dvd_mul_iff_left (by positivity)
  have nope := List.all_eq_true.mp cert s sm
  simp [(cv.mpr dv)] at nope

private theorem fromCubes {n p q : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (pa : p∣padicValNat 2 n) (pp : p.Prime) (qp : q.Prime) (lo : 112202≤p) (q3 : ¬q∣3)
    (cap : q≤1000000000) (row : (p,q)∈survivors) (upper : p<2^28)
    (cert : ([2,11,17,19,41,53,79]:List ℕ).all (fun s => FiveSparseKeys.shiftResidue p q (s^3) != 0)=true) :
    2≤(orderFamily n S p).card := by
  apply family_of_no_cubes D big h13 pp lo pa qp q3 cap row
  intro R eq s sm
  have fac : 3*q*R=2^p+1 := by rw [Nat.mul_assoc,←eq,prime_block_formula pp (by omega)]
  apply rem_cubes fac qp.pos upper cert s
  rcases D.shape with sh|sh <;> rw [sh] at sm <;> simp only [Finset.mem_insert,Finset.mem_singleton] at sm <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] <;> tauto

theorem indirect {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pa : p∣padicValNat 2 n) (mem : p∈leftover) : 2≤(orderFamily n S p).card := by
  simp only [leftover,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fromCubes (q:=963763) D big h13 pa batchPrime160627 batchPrime963763 (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact fromCubes (q:=22402291) D big h13 pa batchPrime746743 batchPrime22402291 (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact fromCubes (q:=413238187) D big h13 pa batchPrime2550853 batchPrime413238187 (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact fromCubes (q:=67153987) D big h13 pa batchPrime3730777 batchPrime67153987 (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact fromCubes (q:=247955971) D big h13 pa batchPrime8265199 batchPrime247955971 (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact fromCubes (q:=356969203) D big h13 pa batchPrime59494867 batchPrime356969203 (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact fromCubes (q:=620662723) D big h13 pa batchPrime103443787 batchPrime620662723 (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact fromCubes (q:=999758923) D big h13 pa batchPrime166626487 batchPrime999758923 (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
theorem catalog_cases {n p q : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (hi : 7<p) (pa : p∣padicValNat 2 n)
    (row : (p,q)∈FiveHundredRows.rows) : 2≤(orderFamily n S p).card := by
  have tab : FiveHundredRows.rows.all (fun t => !(decide (7<t.1) && !(decide (7∣t.1))) ||
    directIndices.contains t.1 || leftover.contains t.1 || ([32477899,96713587,160368127]:List ℕ).contains t.1)=true := by decide +kernel
  have h := List.all_eq_true.mp tab (p,q) row
  have n7 : ¬7∣p := fun h => (by omega : 7≠p) ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp h)
  simp only [hi,n7,decide_false,Bool.not_false,decide_true,Bool.and_self,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with (a|b)|c
  · exact (direct D big h13 pa a).trans (Finset.card_le_card (family_inclusion D pp pa (by omega)))
  · exact indirect D big h13 pa b
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with rfl|rfl|rfl
    · exfalso
      rcases (Nat.dvd_prime pp).mp (by decide : 2437∣32477899) with h|h <;> omega
    · exfalso
      rcases (Nat.dvd_prime pp).mp (by decide : 5323∣96713587) with h|h <;> omega
    · exfalso
      rcases (Nat.dvd_prime pp).mp (by decide : 5281∣160368127) with h|h <;> omega

end FivePrimeComplements
#print axioms FivePrimeComplements.direct
#print axioms FivePrimeComplements.indirect
#print axioms FivePrimeComplements.catalog_cases
