import FiveTightOrders
import FiveBinaryPackingGrowth
namespace FiveBinaryPacking
open FiveNoFive FiveParentCatalog FiveTightOrders Finset
set_option maxRecDepth 28000
set_option maxHeartbeats 18000000
private theorem localPrime631 : Nat.Prime 631 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=10) (fs:=[(2,1),(3,2),(5,1),(7,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime1181 : Nat.Prime 1181 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=11) (fs:=[(2,2),(5,1),(59,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime14173 : Nat.Prime 14173 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=14) (fs:=[(2,2),(3,1),(1181,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime1181
private theorem localPrime23977 : Nat.Prime 23977 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=15) (fs:=[(2,3),(3,4),(37,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime1409 : Nat.Prime 1409 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,7),(11,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime160627 : Nat.Prime 160627 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=18) (fs:=[(2,1),(3,1),(19,1),(1409,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime1409
private theorem localPrime963763 : Nat.Prime 963763 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=20) (fs:=[(2,1),(3,1),(160627,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime160627
private theorem localPrime1429 : Nat.Prime 1429 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=11) (fs:=[(2,2),(3,1),(7,1),(17,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime3841153 : Nat.Prime 3841153 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=22) (fs:=[(2,7),(3,1),(7,1),(1429,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime1429
private theorem localPrime653 : Nat.Prime 653 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,2),(163,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime1307 : Nat.Prime 1307 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,1),(653,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact localPrime653
private theorem localPrime1082197 : Nat.Prime 1082197 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=21) (fs:=[(2,2),(3,2),(23,1),(1307,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime1307
private theorem localPrime6493183 : Nat.Prime 6493183 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=23) (fs:=[(2,1),(3,1),(1082197,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime1082197
private theorem localPrime3571 : Nat.Prime 3571 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,1),(3,1),(5,1),(7,1),(17,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime1199857 : Nat.Prime 1199857 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=21) (fs:=[(2,4),(3,1),(7,1),(3571,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime3571
private theorem localPrime143982841 : Nat.Prime 143982841 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=28) (fs:=[(2,3),(3,1),(5,1),(1199857,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime1199857
private theorem localPrime1150363 : Nat.Prime 1150363 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=21) (fs:=[(2,1),(3,7),(263,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime6902179 : Nat.Prime 6902179 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=23) (fs:=[(2,1),(3,1),(1150363,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime1150363
private theorem localPrime207065371 : Nat.Prime 207065371 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=28) (fs:=[(2,1),(3,1),(5,1),(6902179,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime6902179
private theorem localPrime2767 : Nat.Prime 2767 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=12) (fs:=[(2,1),(3,1),(461,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime16603 : Nat.Prime 16603 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=15) (fs:=[(2,1),(3,1),(2767,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime2767
private theorem localPrime43533067 : Nat.Prime 43533067 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=26) (fs:=[(2,1),(3,1),(19,1),(23,1),(16603,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime16603
private theorem localPrime261198403 : Nat.Prime 261198403 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=28) (fs:=[(2,1),(3,1),(43533067,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime43533067
private theorem localPrime6229 : Nat.Prime 6229 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(3,2),(173,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem localPrime73589407 : Nat.Prime 73589407 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=27) (fs:=[(2,1),(3,1),(11,1),(179,1),(6229,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime6229
private theorem localPrime441536443 : Nat.Prime 441536443 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,1),(73589407,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact localPrime73589407
private theorem tight43and23950483 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 43) (y : Hit n 23950483) : False := by
  exact (by decide : 43≠23950483) (pack53LowGroup1 D 43 (by decide) 23950483 (by decide) x y)
private theorem tight43and80159137 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 43) (y : Hit n 80159137) : False := by
  exact (by decide : 43≠80159137) (pack53LowGroup1 D 43 (by decide) 80159137 (by decide) x y)
private theorem tight43and692279617 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 43) (y : Hit n 692279617) : False := by
  exact (by decide : 43≠692279617) (pack53LowGroup1 D 43 (by decide) 692279617 (by decide) x y)
private theorem tight43and716446417 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 43) (y : Hit n 716446417) : False := by
  exact (by decide : 43≠716446417) (pack53LowGroup1 D 43 (by decide) 716446417 (by decide) x y)
private theorem tight23950483and80159137 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 23950483) (y : Hit n 80159137) : False := by
  exact (by decide : 23950483≠80159137) (pack53LowGroup1 D 23950483 (by decide) 80159137 (by decide) x y)
private theorem tight23950483and692279617 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 23950483) (y : Hit n 692279617) : False := by
  exact (by decide : 23950483≠692279617) (pack53LowGroup1 D 23950483 (by decide) 692279617 (by decide) x y)
private theorem tight23950483and716446417 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 23950483) (y : Hit n 716446417) : False := by
  exact (by decide : 23950483≠716446417) (pack53LowGroup1 D 23950483 (by decide) 716446417 (by decide) x y)
private theorem tight80159137and692279617 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 80159137) (y : Hit n 692279617) : False := by
  exact (by decide : 80159137≠692279617) (pack53LowGroup1 D 80159137 (by decide) 692279617 (by decide) x y)
private theorem tight80159137and716446417 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 80159137) (y : Hit n 716446417) : False := by
  exact (by decide : 80159137≠716446417) (pack53LowGroup1 D 80159137 (by decide) 716446417 (by decide) x y)
private theorem tight692279617and716446417 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 692279617) (y : Hit n 716446417) : False := by
  exact (by decide : 692279617≠716446417) (pack53LowGroup1 D 692279617 (by decide) 716446417 (by decide) x y)
private theorem tight56381587and314375353 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 56381587) (y : Hit n 314375353) : False := by
  exact (by decide : 56381587≠314375353) (pack53LowGroup3 D 56381587 (by decide) 314375353 (by decide) x y)
private theorem tight56381587and466690633 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 56381587) (y : Hit n 466690633) : False := by
  exact (by decide : 56381587≠466690633) (pack53LowGroup3 D 56381587 (by decide) 466690633 (by decide) x y)
private theorem tight56381587and758117923 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 56381587) (y : Hit n 758117923) : False := by
  exact (by decide : 56381587≠758117923) (pack53LowGroup3 D 56381587 (by decide) 758117923 (by decide) x y)
private theorem tight314375353and466690633 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 314375353) (y : Hit n 466690633) : False := by
  exact (by decide : 314375353≠466690633) (pack53LowGroup3 D 314375353 (by decide) 466690633 (by decide) x y)
private theorem tight314375353and758117923 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 314375353) (y : Hit n 758117923) : False := by
  exact (by decide : 314375353≠758117923) (pack53LowGroup3 D 314375353 (by decide) 758117923 (by decide) x y)
private theorem tight466690633and758117923 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 466690633) (y : Hit n 758117923) : False := by
  exact (by decide : 466690633≠758117923) (pack53LowGroup3 D 466690633 (by decide) 758117923 (by decide) x y)
private theorem tight963763and261198403 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 963763) (y : Hit n 261198403) : False := by
  have d963763 : 963763∣n := to_n localPrime963763 (by decide) (x.trans (seed D))
  have d14173 : 14173∣n := ordinary_successor D localPrime963763 (by decide) (outside_actual D (by decide)) d963763 localPrime14173 (by decide) (by decide)
  have sx : Supplies n 14173 373 := FiveBinaryPacking.ordinary_supply D localPrime14173 (by decide) (outside_actual D (by decide)) d14173 (by decide)
  have d261198403 : 261198403∣n := to_n localPrime261198403 (by decide) (y.trans (seed D))
  have d3841153 : 3841153∣n := ordinary_successor D localPrime261198403 (by decide) (outside_actual D (by decide)) d261198403 localPrime3841153 (by decide) (by decide)
  have sy : Supplies n 3841153 373 := FiveBinaryPacking.ordinary_supply D localPrime3841153 (by decide) (outside_actual D (by decide)) d3841153 (by decide)
  exact clash D (by decide : 14173≠3841153) (by norm_num1 : Nat.Prime 373) (by decide) (outside_actual D (by decide)) sx sy
private theorem tight963763and441536443 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 963763) (y : Hit n 441536443) : False := by
  exact (by decide : 963763≠441536443) (pack53LowGroup7 D 963763 (by decide) 441536443 (by decide) x y)
private theorem tight261198403and441536443 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 261198403) (y : Hit n 441536443) : False := by
  have d261198403 : 261198403∣n := to_n localPrime261198403 (by decide) (x.trans (seed D))
  have d3841153 : 3841153∣n := ordinary_successor D localPrime261198403 (by decide) (outside_actual D (by decide)) d261198403 localPrime3841153 (by decide) (by decide)
  have sx : Supplies n 3841153 373 := FiveBinaryPacking.ordinary_supply D localPrime3841153 (by decide) (outside_actual D (by decide)) d3841153 (by decide)
  have d441536443 : 441536443∣n := to_n localPrime441536443 (by decide) (y.trans (seed D))
  have d6493183 : 6493183∣n := ordinary_successor D localPrime441536443 (by decide) (outside_actual D (by decide)) d441536443 localPrime6493183 (by decide) (by decide)
  have sy : Supplies n 6493183 373 := FiveBinaryPacking.ordinary_supply D localPrime6493183 (by decide) (outside_actual D (by decide)) d6493183 (by decide)
  exact clash D (by decide : 3841153≠6493183) (by norm_num1 : Nat.Prime 373) (by decide) (outside_actual D (by decide)) sx sy
private theorem tight85469947and250639321 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 85469947) (y : Hit n 250639321) : False := by
  exact (by decide : 85469947≠250639321) (pack53LowGroup2 D 85469947 (by decide) 250639321 (by decide) x y)
private theorem tight85469947and673704763 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 85469947) (y : Hit n 673704763) : False := by
  exact (by decide : 85469947≠673704763) (pack53LowGroup2 D 85469947 (by decide) 673704763 (by decide) x y)
private theorem tight250639321and673704763 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 250639321) (y : Hit n 673704763) : False := by
  exact (by decide : 250639321≠673704763) (pack53LowGroup2 D 250639321 (by decide) 673704763 (by decide) x y)
private theorem tight143982841and207065371 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 143982841) (y : Hit n 207065371) : False := by
  have d143982841 : 143982841∣n := to_n localPrime143982841 (by decide) (x.trans (seed D))
  have sx : Supplies n 143982841 631 := FiveBinaryPacking.ordinary_supply D localPrime143982841 (by decide) (outside_actual D (by decide)) d143982841 (by decide)
  have d207065371 : 207065371∣n := to_n localPrime207065371 (by decide) (y.trans (seed D))
  have d23977 : 23977∣n := ordinary_successor D localPrime207065371 (by decide) (outside_actual D (by decide)) d207065371 localPrime23977 (by decide) (by decide)
  have sy : Supplies n 23977 631 := FiveBinaryPacking.ordinary_supply D localPrime23977 (by decide) (outside_actual D (by decide)) d23977 (by decide)
  exact clash D (by decide : 143982841≠23977) localPrime631 (by decide) (outside_actual D (by decide)) sx sy
private theorem tight53101123and997068427 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 53101123) (y : Hit n 997068427) : False := by
  exact (by decide : 53101123≠997068427) (pack53LowGroup6 D 53101123 (by decide) 997068427 (by decide) x y)
private theorem tight1222603and356969203 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 1222603) (y : Hit n 356969203) : False := by
  exact (by decide : 1222603≠356969203) (pack53LowGroup5 D 1222603 (by decide) 356969203 (by decide) x y)
private theorem tight21283and612348937 {n : ℕ} {S : Finset ℕ} (D : Data n S) (x : Hit n 21283) (y : Hit n 612348937) : False := by
  exact (by decide : 21283≠612348937) (pack53LowGroup4 D 21283 (by decide) 612348937 (by decide) x y)
private theorem group0 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [43,23950483,80159137,692279617,716446417] :=
  (noPair_cons (against_cons (tight43and23950483 D) (against_cons (tight43and80159137 D) (against_cons (tight43and692279617 D) (against_cons (tight43and716446417 D) (against_nil n 43))))) (noPair_cons (against_cons (tight23950483and80159137 D) (against_cons (tight23950483and692279617 D) (against_cons (tight23950483and716446417 D) (against_nil n 23950483)))) (noPair_cons (against_cons (tight80159137and692279617 D) (against_cons (tight80159137and716446417 D) (against_nil n 80159137))) (noPair_cons (against_cons (tight692279617and716446417 D) (against_nil n 692279617)) (noPair_cons (against_nil n 716446417) (noPair_nil n))))))
private theorem group1 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [56381587,314375353,466690633,758117923] :=
  (noPair_cons (against_cons (tight56381587and314375353 D) (against_cons (tight56381587and466690633 D) (against_cons (tight56381587and758117923 D) (against_nil n 56381587)))) (noPair_cons (against_cons (tight314375353and466690633 D) (against_cons (tight314375353and758117923 D) (against_nil n 314375353))) (noPair_cons (against_cons (tight466690633and758117923 D) (against_nil n 466690633)) (noPair_cons (against_nil n 758117923) (noPair_nil n)))))
private theorem group2 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [963763,261198403,441536443] :=
  (noPair_cons (against_cons (tight963763and261198403 D) (against_cons (tight963763and441536443 D) (against_nil n 963763))) (noPair_cons (against_cons (tight261198403and441536443 D) (against_nil n 261198403)) (noPair_cons (against_nil n 441536443) (noPair_nil n))))
private theorem group3 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [85469947,250639321,673704763] :=
  (noPair_cons (against_cons (tight85469947and250639321 D) (against_cons (tight85469947and673704763 D) (against_nil n 85469947))) (noPair_cons (against_cons (tight250639321and673704763 D) (against_nil n 250639321)) (noPair_cons (against_nil n 673704763) (noPair_nil n))))
private theorem group4 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [143982841,207065371] :=
  (noPair_cons (against_cons (tight143982841and207065371 D) (against_nil n 143982841)) (noPair_cons (against_nil n 207065371) (noPair_nil n)))
private theorem group5 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [53101123,997068427] :=
  (noPair_cons (against_cons (tight53101123and997068427 D) (against_nil n 53101123)) (noPair_cons (against_nil n 997068427) (noPair_nil n)))
private theorem group6 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [1222603,356969203] :=
  (noPair_cons (against_cons (tight1222603and356969203 D) (against_nil n 1222603)) (noPair_cons (against_nil n 356969203) (noPair_nil n)))
private theorem group7 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [21283,612348937] :=
  (noPair_cons (against_cons (tight21283and612348937 D) (against_nil n 21283)) (noPair_cons (against_nil n 612348937) (noPair_nil n)))
private theorem group8 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [438937] :=
  (noPair_cons (against_nil n 438937) (noPair_nil n))
private theorem group9 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [137182867] :=
  (noPair_cons (against_nil n 137182867) (noPair_nil n))
private theorem group10 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [426194827] :=
  (noPair_cons (against_nil n 426194827) (noPair_nil n))
private theorem group11 {n : ℕ} {S : Finset ℕ} (D : Data n S) : NoPair n [3] :=
  (noPair_cons (against_nil n 3) (noPair_nil n))
private def groups := [[43,23950483,80159137,692279617,716446417],[56381587,314375353,466690633,758117923],[963763,261198403,441536443],[85469947,250639321,673704763],[143982841,207065371],[53101123,997068427],[1222603,356969203],[21283,612348937],[438937],[137182867],[426194827],[3]]
theorem low_twelve {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2) {b : ℕ} (ba : b∣padicValNat 2 n) : (smallBinary b).card≤12 := by
  apply (pack_bound groups (smallBinary b) ?sep ?hit ?cov).trans (by decide : groups.length≤12)
  case sep =>
    intro g m
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact group0 D
    · exact group1 D
    · exact group2 D
    · exact group3 D
    · exact group4 D
    · exact group5 D
    · exact group6 D
    · exact group7 D
    · exact group8 D
    · exact group9 D
    · exact group10 D
    · exact group11 D
  case hit =>
    intro q qm
    exact (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp qm).1).trans (binary_lift D ba)
  case cov =>
    intro q qm
    obtain ⟨mem,cap⟩ := Finset.mem_filter.mp qm
    obtain ⟨qp,hit,_⟩ := Nat.mem_primeFactors.mp mem
    obtain ⟨d,row,_⟩ := (low_iff D big h13 low ba qp cap).mp hit
    have tab : kept53Low.all (fun t => groups.any (fun g => g.contains t.2))=true := by decide +kernel
    simpa only [List.any_eq_true,List.contains_iff_mem] using List.all_eq_true.mp tab (d,q) row

theorem low_large_twelve {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2)
    (ba : b∣padicValNat 2 n) : b.divisors.card+FivePairPowers.pairWeight b≤
      12+((2^b+1).primeFactors.filter (1000000000<·)).card :=
  large_from_cap D ba (low_twelve D big h13 low ba)
end FiveBinaryPacking
#print axioms FiveBinaryPacking.low_twelve
#print axioms FiveBinaryPacking.low_large_twelve
