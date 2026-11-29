import FiveBothDivisorExclusions
namespace FiveBothFurtherExclusions
open FiveNoFive
set_option maxRecDepth 30000
set_option maxHeartbeats 25000000
private theorem batchPrime569 : Nat.Prime 569 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=10) (fs:=[(2,3),(71,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1451 : Nat.Prime 1451 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,1),(5,2),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1733 : Nat.Prime 1733 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,2),(433,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime2129 : Nat.Prime 2129 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=12) (fs:=[(2,4),(7,1),(19,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime2213 : Nat.Prime 2213 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,2),(7,1),(79,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime3697 : Nat.Prime 3697 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=12) (fs:=[(2,4),(3,1),(7,1),(11,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime5333 : Nat.Prime 5333 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(31,1),(43,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime6841 : Nat.Prime 6841 := by
  apply FermatIndexClosure.prime_certificate (a:=22) (fuel:=13) (fs:=[(2,3),(3,2),(5,1),(19,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime10657 : Nat.Prime 10657 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=14) (fs:=[(2,5),(3,2),(37,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime21313 : Nat.Prime 21313 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=15) (fs:=[(2,6),(3,2),(37,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime35911 : Nat.Prime 35911 := by
  apply FermatIndexClosure.prime_certificate (a:=12) (fuel:=16) (fs:=[(2,1),(3,3),(5,1),(7,1),(19,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime39619 : Nat.Prime 39619 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=16) (fs:=[(2,1),(3,2),(31,1),(71,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime170503 : Nat.Prime 170503 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=18) (fs:=[(2,1),(3,1),(157,1),(181,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1201 : Nat.Prime 1201 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=11) (fs:=[(2,4),(3,1),(5,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime7207 : Nat.Prime 7207 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13) (fs:=[(2,1),(3,1),(1201,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1201
private theorem batchPrime562147 : Nat.Prime 562147 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=20) (fs:=[(2,1),(3,1),(13,1),(7207,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime7207
private theorem batchPrime2677 : Nat.Prime 2677 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,2),(3,1),(223,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime10709 : Nat.Prime 10709 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=14) (fs:=[(2,2),(2677,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime2677
private theorem batchPrime663959 : Nat.Prime 663959 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=20) (fs:=[(2,1),(31,1),(10709,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime10709
private theorem batchPrime2903 : Nat.Prime 2903 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=12) (fs:=[(2,1),(1451,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime1451
private theorem batchPrime1225067 : Nat.Prime 1225067 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=21) (fs:=[(2,1),(211,1),(2903,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2903
private theorem batchPrime1676221 : Nat.Prime 1676221 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=21) (fs:=[(2,2),(3,1),(5,1),(7,1),(13,1),(307,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime202753 : Nat.Prime 202753 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=18) (fs:=[(2,11),(3,2),(11,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime2433037 : Nat.Prime 2433037 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=22) (fs:=[(2,2),(3,1),(202753,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime202753
private theorem batchPrime3672593 : Nat.Prime 3672593 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=22) (fs:=[(2,4),(7,1),(11,2),(271,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4866073 : Nat.Prime 4866073 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=23) (fs:=[(2,3),(3,1),(202753,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime202753
private theorem batchPrime9677 : Nat.Prime 9677 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=14) (fs:=[(2,2),(41,1),(59,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime870931 : Nat.Prime 870931 := by
  apply FermatIndexClosure.prime_certificate (a:=12) (fuel:=20) (fs:=[(2,1),(3,2),(5,1),(9677,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime9677
private theorem batchPrime5225587 : Nat.Prime 5225587 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=23) (fs:=[(2,1),(3,1),(870931,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime870931
private theorem batchPrime7583 : Nat.Prime 7583 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=13) (fs:=[(2,1),(17,1),(223,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime5414263 : Nat.Prime 5414263 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=23) (fs:=[(2,1),(3,1),(7,1),(17,1),(7583,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime7583
private theorem batchPrime1667 : Nat.Prime 1667 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,1),(7,2),(17,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime23339 : Nat.Prime 23339 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=15) (fs:=[(2,1),(7,1),(1667,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1667
private theorem batchPrime560137 : Nat.Prime 560137 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=20) (fs:=[(2,3),(3,1),(23339,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime23339
private theorem batchPrime10082467 : Nat.Prime 10082467 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=24) (fs:=[(2,1),(3,2),(560137,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime560137
private theorem batchPrime727 : Nat.Prime 727 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=10) (fs:=[(2,1),(3,1),(11,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1932367 : Nat.Prime 1932367 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=21) (fs:=[(2,1),(3,1),(443,1),(727,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime727
private theorem batchPrime11594203 : Nat.Prime 11594203 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=24) (fs:=[(2,1),(3,1),(1932367,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1932367
private theorem batchPrime83557 : Nat.Prime 83557 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=17) (fs:=[(2,2),(3,2),(11,1),(211,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime501343 : Nat.Prime 501343 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=19) (fs:=[(2,1),(3,1),(83557,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime83557
private theorem batchPrime12032233 : Nat.Prime 12032233 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=24) (fs:=[(2,3),(3,1),(501343,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime501343
private theorem batchPrime37987 : Nat.Prime 37987 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=16) (fs:=[(2,1),(3,1),(13,1),(487,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime3190909 : Nat.Prime 3190909 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=22) (fs:=[(2,2),(3,1),(7,1),(37987,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime37987
private theorem batchPrime12763637 : Nat.Prime 12763637 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=24) (fs:=[(2,2),(3190909,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime3190909
private theorem batchPrime489679 : Nat.Prime 489679 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=19) (fs:=[(2,1),(3,1),(7,1),(89,1),(131,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime14690371 : Nat.Prime 14690371 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=24) (fs:=[(2,1),(3,1),(5,1),(489679,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime489679
private theorem batchPrime650227 : Nat.Prime 650227 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=20) (fs:=[(2,1),(3,1),(307,1),(353,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime15605449 : Nat.Prime 15605449 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=24) (fs:=[(2,3),(3,1),(650227,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime650227
private theorem batchPrime12641 : Nat.Prime 12641 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,5),(5,1),(79,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime17065351 : Nat.Prime 17065351 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=25) (fs:=[(2,1),(3,3),(5,2),(12641,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime12641
private theorem batchPrime2267 : Nat.Prime 2267 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,1),(11,1),(103,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4230223 : Nat.Prime 4230223 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=23) (fs:=[(2,1),(3,1),(311,1),(2267,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2267
private theorem batchPrime25381339 : Nat.Prime 25381339 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=25) (fs:=[(2,1),(3,1),(4230223,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime4230223
private theorem batchPrime1613 : Nat.Prime 1613 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,2),(13,1),(31,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime32261 : Nat.Prime 32261 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=15) (fs:=[(2,2),(5,1),(1613,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1613
private theorem batchPrime967831 : Nat.Prime 967831 := by
  apply FermatIndexClosure.prime_certificate (a:=15) (fuel:=20) (fs:=[(2,1),(3,1),(5,1),(32261,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime32261
private theorem batchPrime29034931 : Nat.Prime 29034931 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=25) (fs:=[(2,1),(3,1),(5,1),(967831,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime967831
private theorem batchPrime45281 : Nat.Prime 45281 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,5),(5,1),(283,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4437539 : Nat.Prime 4437539 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=23) (fs:=[(2,1),(7,2),(45281,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime45281
private theorem batchPrime35500313 : Nat.Prime 35500313 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=26) (fs:=[(2,3),(4437539,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime4437539
private theorem batchPrime557 : Nat.Prime 557 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,2),(139,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime773 : Nat.Prime 773 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,2),(193,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime12916831 : Nat.Prime 12916831 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=24) (fs:=[(2,1),(3,1),(5,1),(557,1),(773,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime557
  · exact batchPrime773
private theorem batchPrime77500987 : Nat.Prime 77500987 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=27) (fs:=[(2,1),(3,1),(12916831,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime12916831
private theorem batchPrime571 : Nat.Prime 571 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=10) (fs:=[(2,1),(3,1),(5,1),(19,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1109 : Nat.Prime 1109 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,2),(277,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime18997171 : Nat.Prime 18997171 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=25) (fs:=[(2,1),(3,1),(5,1),(571,1),(1109,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime571
  · exact batchPrime1109
private theorem batchPrime113983027 : Nat.Prime 113983027 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=27) (fs:=[(2,1),(3,1),(18997171,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime18997171
private theorem batchPrime106261 : Nat.Prime 106261 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=17) (fs:=[(2,2),(3,1),(5,1),(7,1),(11,1),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1275133 : Nat.Prime 1275133 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=21) (fs:=[(2,2),(3,1),(106261,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime106261
private theorem batchPrime145365163 : Nat.Prime 145365163 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=28) (fs:=[(2,1),(3,1),(19,1),(1275133,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1275133
private theorem batchPrime10337 : Nat.Prime 10337 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,5),(17,1),(19,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime6760399 : Nat.Prime 6760399 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=23) (fs:=[(2,1),(3,1),(109,1),(10337,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime10337
private theorem batchPrime202811971 : Nat.Prime 202811971 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=28) (fs:=[(2,1),(3,1),(5,1),(6760399,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime6760399
private theorem batchPrime701 : Nat.Prime 701 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,2),(5,2),(7,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4492009 : Nat.Prime 4492009 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=23) (fs:=[(2,3),(3,2),(89,1),(701,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime701
private theorem batchPrime215616433 : Nat.Prime 215616433 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=28) (fs:=[(2,4),(3,1),(4492009,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime4492009
private theorem batchPrime2521 : Nat.Prime 2521 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=12) (fs:=[(2,3),(3,2),(5,1),(7,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime252101 : Nat.Prime 252101 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=18) (fs:=[(2,2),(5,2),(2521,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2521
private theorem batchPrime1512607 : Nat.Prime 1512607 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=21) (fs:=[(2,1),(3,1),(252101,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime252101
private theorem batchPrime45378211 : Nat.Prime 45378211 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=26) (fs:=[(2,1),(3,1),(5,1),(1512607,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1512607
private theorem batchPrime272269267 : Nat.Prime 272269267 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,1),(45378211,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime45378211
private theorem batchPrime21577 : Nat.Prime 21577 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=15) (fs:=[(2,3),(3,1),(29,1),(31,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime50878567 : Nat.Prime 50878567 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=26) (fs:=[(2,1),(3,2),(131,1),(21577,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime21577
private theorem batchPrime305271403 : Nat.Prime 305271403 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,1),(50878567,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime50878567
private theorem batchPrime907183 : Nat.Prime 907183 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=20) (fs:=[(2,1),(3,2),(101,1),(499,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime326585881 : Nat.Prime 326585881 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=29) (fs:=[(2,3),(3,2),(5,1),(907183,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime907183
private theorem batchPrime51349 : Nat.Prime 51349 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=16) (fs:=[(2,2),(3,1),(11,1),(389,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime55148827 : Nat.Prime 55148827 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=26) (fs:=[(2,1),(3,1),(179,1),(51349,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime51349
private theorem batchPrime330892963 : Nat.Prime 330892963 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,1),(55148827,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime55148827
private theorem batchPrime2377 : Nat.Prime 2377 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=12) (fs:=[(2,3),(3,3),(11,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime6067 : Nat.Prime 6067 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,1),(3,2),(337,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime346110217 : Nat.Prime 346110217 := by
  apply FermatIndexClosure.prime_certificate (a:=23) (fuel:=29) (fs:=[(2,3),(3,1),(2377,1),(6067,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2377
  · exact batchPrime6067
private theorem batchPrime8971 : Nat.Prime 8971 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=14) (fs:=[(2,1),(3,1),(5,1),(13,1),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime10226941 : Nat.Prime 10226941 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=24) (fs:=[(2,2),(3,1),(5,1),(19,1),(8971,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime8971
private theorem batchPrime61361647 : Nat.Prime 61361647 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=26) (fs:=[(2,1),(3,1),(10226941,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime10226941
private theorem batchPrime368169883 : Nat.Prime 368169883 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,1),(61361647,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime61361647
private theorem batchPrime1609 : Nat.Prime 1609 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=11) (fs:=[(2,3),(3,1),(67,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1911493 : Nat.Prime 1911493 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=21) (fs:=[(2,2),(3,3),(11,1),(1609,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1609
private theorem batchPrime401413531 : Nat.Prime 401413531 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,1),(5,1),(7,1),(1911493,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1911493
private theorem batchPrime9841261 : Nat.Prime 9841261 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=24) (fs:=[(2,2),(3,1),(5,1),(11,1),(13,1),(31,1),(37,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime413332963 : Nat.Prime 413332963 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,1),(7,1),(9841261,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime9841261
private theorem batchPrime2464603 : Nat.Prime 2464603 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=22) (fs:=[(2,1),(3,1),(7,2),(83,1),(101,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime73938091 : Nat.Prime 73938091 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=27) (fs:=[(2,1),(3,1),(5,1),(2464603,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2464603
private theorem batchPrime443628547 : Nat.Prime 443628547 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=29) (fs:=[(2,1),(3,1),(73938091,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime73938091
private theorem batchPrime36947 : Nat.Prime 36947 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=16) (fs:=[(2,1),(7,2),(13,1),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime13300921 : Nat.Prime 13300921 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=24) (fs:=[(2,3),(3,2),(5,1),(36947,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime36947
private theorem batchPrime79805527 : Nat.Prime 79805527 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=27) (fs:=[(2,1),(3,1),(13300921,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime13300921
private theorem batchPrime478833163 : Nat.Prime 478833163 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,1),(79805527,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime79805527
private theorem batchPrime7853 : Nat.Prime 7853 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(13,1),(151,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime251297 : Nat.Prime 251297 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=18) (fs:=[(2,5),(7853,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime7853
private theorem batchPrime125145907 : Nat.Prime 125145907 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=27) (fs:=[(2,1),(3,1),(83,1),(251297,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime251297
private theorem batchPrime750875443 : Nat.Prime 750875443 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=30) (fs:=[(2,1),(3,1),(125145907,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime125145907
private theorem batchPrime659 : Nat.Prime 659 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,1),(7,1),(47,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime5273 : Nat.Prime 5273 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13) (fs:=[(2,3),(659,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime659
private theorem batchPrime63277 : Nat.Prime 63277 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=16) (fs:=[(2,2),(3,1),(5273,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime5273
private theorem batchPrime970036411 : Nat.Prime 970036411 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=30) (fs:=[(2,1),(3,1),(5,1),(7,1),(73,1),(63277,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime63277
private theorem batchPrime887 : Nat.Prime 887 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=10) (fs:=[(2,1),(443,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime771691 : Nat.Prime 771691 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=20) (fs:=[(2,1),(3,1),(5,1),(29,1),(887,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime887
private theorem batchPrime1064933581 : Nat.Prime 1064933581 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=30) (fs:=[(2,2),(3,1),(5,1),(23,1),(771691,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime771691
private theorem batchPrime10687 : Nat.Prime 10687 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=14) (fs:=[(2,1),(3,1),(13,1),(137,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime3825947 : Nat.Prime 3825947 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=22) (fs:=[(2,1),(179,1),(10687,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime10687
private theorem batchPrime1247258723 : Nat.Prime 1247258723 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=31) (fs:=[(2,1),(163,1),(3825947,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime3825947
private theorem batchPrime4211 : Nat.Prime 4211 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=13) (fs:=[(2,1),(5,1),(421,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime8423 : Nat.Prime 8423 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=14) (fs:=[(2,1),(4211,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime4211
private theorem batchPrime6418327 : Nat.Prime 6418327 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=23) (fs:=[(2,1),(3,1),(127,1),(8423,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime8423
private theorem batchPrime1886988139 : Nat.Prime 1886988139 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=31) (fs:=[(2,1),(3,1),(7,2),(6418327,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime6418327
private theorem batchPrime52361 : Nat.Prime 52361 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=16) (fs:=[(2,3),(5,1),(7,1),(11,1),(17,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1361387 : Nat.Prime 1361387 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=21) (fs:=[(2,1),(13,1),(52361,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime52361
private theorem batchPrime24504967 : Nat.Prime 24504967 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=25) (fs:=[(2,1),(3,2),(1361387,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1361387
private theorem batchPrime1911387427 : Nat.Prime 1911387427 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=31) (fs:=[(2,1),(3,1),(13,1),(24504967,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime24504967
private theorem batchPrime2129867161 : Nat.Prime 2129867161 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=31) (fs:=[(2,3),(3,1),(5,1),(23,1),(771691,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime771691
private theorem batchPrime8081 : Nat.Prime 8081 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13) (fs:=[(2,4),(5,1),(101,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4121311 : Nat.Prime 4121311 := by
  apply FermatIndexClosure.prime_certificate (a:=12) (fuel:=22) (fs:=[(2,1),(3,1),(5,1),(17,1),(8081,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime8081
private theorem batchPrime2176052209 : Nat.Prime 2176052209 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=32) (fs:=[(2,4),(3,1),(11,1),(4121311,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime4121311
private theorem batchPrime7764391 : Nat.Prime 7764391 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=23) (fs:=[(2,1),(3,3),(5,1),(149,1),(193,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime3028112491 : Nat.Prime 3028112491 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=32) (fs:=[(2,1),(3,1),(5,1),(13,1),(7764391,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime7764391
private theorem batchPrime4259734321 : Nat.Prime 4259734321 := by
  apply FermatIndexClosure.prime_certificate (a:=33) (fuel:=32) (fs:=[(2,4),(3,1),(5,1),(23,1),(771691,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime771691
private theorem batchPrime15583 : Nat.Prime 15583 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=14) (fs:=[(2,1),(3,1),(7,2),(53,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime20569561 : Nat.Prime 20569561 := by
  apply FermatIndexClosure.prime_certificate (a:=14) (fuel:=25) (fs:=[(2,3),(3,1),(5,1),(11,1),(15583,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime15583
private theorem batchPrime4319607811 : Nat.Prime 4319607811 := by
  apply FermatIndexClosure.prime_certificate (a:=23) (fuel:=33) (fs:=[(2,1),(3,1),(5,1),(7,1),(20569561,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime20569561
private theorem batchPrime2639701 : Nat.Prime 2639701 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=22) (fs:=[(2,2),(3,2),(5,2),(7,1),(419,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4989034891 : Nat.Prime 4989034891 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=33) (fs:=[(2,1),(3,3),(5,1),(7,1),(2639701,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2639701
private theorem batchPrime1181 : Nat.Prime 1181 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=11) (fs:=[(2,2),(5,1),(59,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1289653 : Nat.Prime 1289653 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=21) (fs:=[(2,2),(3,1),(7,1),(13,1),(1181,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1181
private theorem batchPrime5254046323 : Nat.Prime 5254046323 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=33) (fs:=[(2,1),(3,1),(7,1),(97,1),(1289653,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1289653
private theorem batchPrime42967 : Nat.Prime 42967 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,1),(3,2),(7,1),(11,1),(31,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime171869 : Nat.Prime 171869 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=18) (fs:=[(2,2),(42967,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime42967
private theorem batchPrime2062429 : Nat.Prime 2062429 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=21) (fs:=[(2,2),(3,1),(171869,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime171869
private theorem batchPrime6038792113 : Nat.Prime 6038792113 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=33) (fs:=[(2,4),(3,1),(61,1),(2062429,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2062429
private theorem batchPrime743 : Nat.Prime 743 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=10) (fs:=[(2,1),(7,1),(53,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1487 : Nat.Prime 1487 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=11) (fs:=[(2,1),(743,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime743
private theorem batchPrime110039 : Nat.Prime 110039 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=17) (fs:=[(2,1),(37,1),(1487,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1487
private theorem batchPrime12544447 : Nat.Prime 12544447 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=24) (fs:=[(2,1),(3,1),(19,1),(110039,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime110039
private theorem batchPrime6322401289 : Nat.Prime 6322401289 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=33) (fs:=[(2,3),(3,2),(7,1),(12544447,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime12544447
private theorem batchPrime655261 : Nat.Prime 655261 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=20) (fs:=[(2,2),(3,1),(5,1),(67,1),(163,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime3931567 : Nat.Prime 3931567 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=22) (fs:=[(2,1),(3,1),(655261,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime655261
private theorem batchPrime9671654821 : Nat.Prime 9671654821 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=34) (fs:=[(2,2),(3,1),(5,1),(41,1),(3931567,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime3931567
private theorem batchPrime19343309641 : Nat.Prime 19343309641 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=35) (fs:=[(2,3),(3,1),(5,1),(41,1),(3931567,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime3931567
private theorem batchPrime4561 : Nat.Prime 4561 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=13) (fs:=[(2,4),(3,1),(5,1),(19,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime574687 : Nat.Prime 574687 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=20) (fs:=[(2,1),(3,2),(7,1),(4561,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime4561
private theorem batchPrime30250374307 : Nat.Prime 30250374307 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=35) (fs:=[(2,1),(3,1),(31,1),(283,1),(574687,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime574687
private theorem batchPrime90523 : Nat.Prime 90523 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=17) (fs:=[(2,1),(3,2),(47,1),(107,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime362093 : Nat.Prime 362093 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=19) (fs:=[(2,2),(90523,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime90523
private theorem batchPrime724187 : Nat.Prime 724187 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=20) (fs:=[(2,1),(362093,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime362093
private theorem batchPrime56486587 : Nat.Prime 56486587 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=26) (fs:=[(2,1),(3,1),(13,1),(724187,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime724187
private theorem batchPrime82696363369 : Nat.Prime 82696363369 := by
  apply FermatIndexClosure.prime_certificate (a:=41) (fuel:=37) (fs:=[(2,3),(3,1),(61,1),(56486587,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime56486587
private theorem batchPrime2909 : Nat.Prime 2909 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,2),(727,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime727
private theorem batchPrime6689 : Nat.Prime 6689 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13) (fs:=[(2,5),(11,1),(19,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime5177287 : Nat.Prime 5177287 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=23) (fs:=[(2,1),(3,2),(43,1),(6689,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime6689
private theorem batchPrime90364367299 : Nat.Prime 90364367299 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=37) (fs:=[(2,1),(3,1),(2909,1),(5177287,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2909
  · exact batchPrime5177287
private theorem batchPrime883 : Nat.Prime 883 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,1),(3,2),(7,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4432661 : Nat.Prime 4432661 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=23) (fs:=[(2,2),(5,1),(251,1),(883,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime883
private theorem batchPrime26595967 : Nat.Prime 26595967 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=25) (fs:=[(2,1),(3,1),(4432661,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime4432661
private theorem batchPrime99575300449 : Nat.Prime 99575300449 := by
  apply FermatIndexClosure.prime_certificate (a:=31) (fuel:=37) (fs:=[(2,5),(3,2),(13,1),(26595967,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime26595967
private theorem batchPrime1249 : Nat.Prime 1249 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=11) (fs:=[(2,5),(3,1),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime13052051 : Nat.Prime 13052051 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=24) (fs:=[(2,1),(5,2),(11,1),(19,1),(1249,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1249
private theorem batchPrime78312307 : Nat.Prime 78312307 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=27) (fs:=[(2,1),(3,1),(13052051,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime13052051
private theorem batchPrime103372245241 : Nat.Prime 103372245241 := by
  apply FermatIndexClosure.prime_certificate (a:=21) (fuel:=37) (fs:=[(2,3),(3,1),(5,1),(11,1),(78312307,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime78312307
private theorem batchPrime509 : Nat.Prime 509 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=9) (fs:=[(2,2),(127,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime6129421 : Nat.Prime 6129421 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=23) (fs:=[(2,2),(3,1),(5,1),(11,1),(37,1),(251,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime131034762139 : Nat.Prime 131034762139 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=37) (fs:=[(2,1),(3,1),(7,1),(509,1),(6129421,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime509
  · exact batchPrime6129421
private theorem batchPrime47797 : Nat.Prime 47797 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=16) (fs:=[(2,2),(3,1),(7,1),(569,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime569
private theorem batchPrime191189 : Nat.Prime 191189 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=18) (fs:=[(2,2),(47797,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime47797
private theorem batchPrime4943 : Nat.Prime 4943 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=13) (fs:=[(2,1),(7,1),(353,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime9887 : Nat.Prime 9887 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=14) (fs:=[(2,1),(4943,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime4943
private theorem batchPrime189028564301 : Nat.Prime 189028564301 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=38) (fs:=[(2,2),(5,2),(191189,1),(9887,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime191189
  · exact batchPrime9887
private theorem batchPrime206744490481 : Nat.Prime 206744490481 := by
  apply FermatIndexClosure.prime_certificate (a:=29) (fuel:=38) (fs:=[(2,4),(3,1),(5,1),(11,1),(78312307,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime78312307
private theorem batchPrime49811 : Nat.Prime 49811 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=16) (fs:=[(2,1),(5,1),(17,1),(293,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime99623 : Nat.Prime 99623 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=17) (fs:=[(2,1),(49811,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime49811
private theorem batchPrime199247 : Nat.Prime 199247 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=18) (fs:=[(2,1),(99623,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime99623
private theorem batchPrime21917171 : Nat.Prime 21917171 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=25) (fs:=[(2,1),(5,1),(11,1),(199247,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime199247
private theorem batchPrime131503027 : Nat.Prime 131503027 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=27) (fs:=[(2,1),(3,1),(21917171,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime21917171
private theorem batchPrime426069807481 : Nat.Prime 426069807481 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=39) (fs:=[(2,3),(3,4),(5,1),(131503027,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime131503027
private theorem batchPrime2341 : Nat.Prime 2341 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=12) (fs:=[(2,2),(3,2),(5,1),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1607 : Nat.Prime 1607 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=11) (fs:=[(2,1),(11,1),(73,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1861 : Nat.Prime 1861 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,2),(3,1),(5,1),(31,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime53831287 : Nat.Prime 53831287 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=26) (fs:=[(2,1),(3,2),(1607,1),(1861,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1607
  · exact batchPrime1861
private theorem batchPrime756114257203 : Nat.Prime 756114257203 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=40) (fs:=[(2,1),(3,1),(2341,1),(53831287,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2341
  · exact batchPrime53831287
private theorem batchPrime1019 : Nat.Prime 1019 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,1),(509,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime509
private theorem batchPrime2039 : Nat.Prime 2039 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=11) (fs:=[(2,1),(1019,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime1019
private theorem batchPrime28547 : Nat.Prime 28547 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=15) (fs:=[(2,1),(7,1),(2039,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2039
private theorem batchPrime151584571 : Nat.Prime 151584571 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=28) (fs:=[(2,1),(3,2),(5,1),(59,1),(28547,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime28547
private theorem batchPrime1139612804779 : Nat.Prime 1139612804779 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=41) (fs:=[(2,1),(3,1),(7,1),(179,1),(151584571,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime151584571
private theorem batchPrime719 : Nat.Prime 719 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=10) (fs:=[(2,1),(359,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime8629 : Nat.Prime 8629 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=14) (fs:=[(2,2),(3,1),(719,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime719
private theorem batchPrime673063 : Nat.Prime 673063 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=20) (fs:=[(2,1),(3,1),(13,1),(8629,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime8629
private theorem batchPrime1156639919737 : Nat.Prime 1156639919737 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=41) (fs:=[(2,3),(3,1),(7,1),(53,1),(193,1),(673063,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime673063
private theorem batchPrime2333 : Nat.Prime 2333 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,2),(11,1),(53,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1093591 : Nat.Prime 1093591 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=21) (fs:=[(2,1),(3,2),(5,1),(29,1),(419,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime7179492717643 : Nat.Prime 7179492717643 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=43) (fs:=[(2,1),(3,1),(7,1),(67,1),(2333,1),(1093591,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2333
  · exact batchPrime1093591
private theorem batchPrime4933 : Nat.Prime 4933 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(3,2),(137,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime13879 : Nat.Prime 13879 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=14) (fs:=[(2,1),(3,3),(257,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime11236356430627 : Nat.Prime 11236356430627 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=44) (fs:=[(2,1),(3,1),(17,1),(1609,1),(4933,1),(13879,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1609
  · exact batchPrime4933
  · exact batchPrime13879
private theorem batchPrime44381 : Nat.Prime 44381 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=16) (fs:=[(2,2),(5,1),(7,1),(317,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime55233751 : Nat.Prime 55233751 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=26) (fs:=[(2,1),(3,1),(5,4),(11,1),(13,1),(103,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime14707974618787 : Nat.Prime 14707974618787 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=44) (fs:=[(2,1),(3,1),(44381,1),(55233751,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime44381
  · exact batchPrime55233751
private theorem batchPrime5011 : Nat.Prime 5011 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,1),(3,1),(5,1),(167,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime10252507 : Nat.Prime 10252507 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=24) (fs:=[(2,1),(3,1),(11,1),(31,1),(5011,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime5011
private theorem batchPrime16523186341369 : Nat.Prime 16523186341369 := by
  apply FermatIndexClosure.prime_certificate (a:=23) (fuel:=44) (fs:=[(2,3),(3,1),(7,1),(53,1),(181,1),(10252507,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime10252507
private theorem batchPrime59621 : Nat.Prime 59621 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,2),(5,1),(11,1),(271,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime19265401 : Nat.Prime 19265401 := by
  apply FermatIndexClosure.prime_certificate (a:=37) (fuel:=25) (fs:=[(2,3),(3,2),(5,2),(7,1),(11,1),(139,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime48242143866883 : Nat.Prime 48242143866883 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=46) (fs:=[(2,1),(3,1),(7,1),(59621,1),(19265401,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime59621
  · exact batchPrime19265401
private theorem batchPrime653 : Nat.Prime 653 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,2),(163,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1307 : Nat.Prime 1307 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,1),(653,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime653
private theorem batchPrime6113 : Nat.Prime 6113 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13) (fs:=[(2,5),(191,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime12227 : Nat.Prime 12227 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=14) (fs:=[(2,1),(6113,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact batchPrime6113
private theorem batchPrime19807741 : Nat.Prime 19807741 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=25) (fs:=[(2,2),(3,4),(5,1),(12227,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime12227
private theorem batchPrime416445909495883 : Nat.Prime 416445909495883 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=49) (fs:=[(2,1),(3,1),(7,1),(383,1),(1307,1),(19807741,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1307
  · exact batchPrime19807741

private theorem block449 : Forbidden 449 := block_residue (by norm_num1) (by decide) (by decide) (by decide)
private theorem block562147 : Forbidden 562147 := block_step batchPrime562147 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block449)
private theorem block12763637 : Forbidden 12763637 := block_residue batchPrime12763637 (by decide) (by decide) (by decide)
private theorem block970036411 : Forbidden 970036411 := block_step batchPrime970036411 (by decide) (by decide) batchPrime12763637 (by decide) (by decide) (@block12763637)
private theorem block3672593 : Forbidden 3672593 := block_residue batchPrime3672593 (by decide) (by decide) (by decide)
private theorem block14690371 : Forbidden 14690371 := block_step batchPrime14690371 (by decide) (by decide) batchPrime3672593 (by decide) (by decide) (@block3672593)
private theorem block12032233 : Forbidden 12032233 := block_square (r:=127) batchPrime12032233 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block5 : Forbidden 5 := block_residue (by norm_num1) (by decide) (by decide) (by decide)
private theorem block39619 : Forbidden 39619 := block_step batchPrime39619 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block5)
private theorem block30250374307 : Forbidden 30250374307 := block_step batchPrime30250374307 (by decide) (by decide) batchPrime39619 (by decide) (by decide) (@block39619)
private theorem block15605449 : Forbidden 15605449 := block_square (r:=5) batchPrime15605449 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block83 : Forbidden 83 := block_residue (by norm_num1) (by decide) (by decide) (by decide)
private theorem block331 : Forbidden 331 := block_step (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block83)
private theorem block1064933581 : Forbidden 1064933581 := block_step batchPrime1064933581 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block331)
private theorem block2129867161 : Forbidden 2129867161 := block_step batchPrime2129867161 (by decide) (by decide) batchPrime1064933581 (by decide) (by decide) (@block1064933581)
private theorem block4259734321 : Forbidden 4259734321 := block_step batchPrime4259734321 (by decide) (by decide) batchPrime2129867161 (by decide) (by decide) (@block2129867161)
private theorem block5225587 : Forbidden 5225587 := block_square (r:=157) batchPrime5225587 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block326585881 : Forbidden 326585881 := block_square (r:=7) batchPrime326585881 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block569 : Forbidden 569 := block_residue batchPrime569 (by decide) (by decide) (by decide)
private theorem block29034931 : Forbidden 29034931 := block_step batchPrime29034931 (by decide) (by decide) batchPrime569 (by decide) (by decide) (@block569)
private theorem block145365163 : Forbidden 145365163 := block_square (r:=7) batchPrime145365163 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block10657 : Forbidden 10657 := block_square (r:=73) batchPrime10657 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block21313 : Forbidden 21313 := block_step batchPrime21313 (by decide) (by decide) batchPrime10657 (by decide) (by decide) (@block10657)
private theorem block170503 : Forbidden 170503 := block_step batchPrime170503 (by decide) (by decide) batchPrime21313 (by decide) (by decide) (@block21313)
private theorem block11594203 : Forbidden 11594203 := block_step batchPrime11594203 (by decide) (by decide) batchPrime170503 (by decide) (by decide) (@block170503)
private theorem block1451 : Forbidden 1451 := block_residue batchPrime1451 (by decide) (by decide) (by decide)
private theorem block6038792113 : Forbidden 6038792113 := block_step batchPrime6038792113 (by decide) (by decide) batchPrime1451 (by decide) (by decide) (@block1451)
private theorem block349 : Forbidden 349 := block_square (r:=5) (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block9671654821 : Forbidden 9671654821 := block_step batchPrime9671654821 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block349)
private theorem block19343309641 : Forbidden 19343309641 := block_step batchPrime19343309641 (by decide) (by decide) batchPrime9671654821 (by decide) (by decide) (@block9671654821)
private theorem block2176052209 : Forbidden 2176052209 := block_step batchPrime2176052209 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block5)
private theorem block25381339 : Forbidden 25381339 := block_step batchPrime25381339 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block5)
private theorem block3697 : Forbidden 3697 := block_square (r:=43) batchPrime3697 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block215616433 : Forbidden 215616433 := block_step batchPrime215616433 (by decide) (by decide) batchPrime3697 (by decide) (by decide) (@block3697)
private theorem block281 : Forbidden 281 := block_residue (by norm_num1) (by decide) (by decide) (by decide)
private theorem block1156639919737 : Forbidden 1156639919737 := block_step batchPrime1156639919737 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block281)
private theorem block90364367299 : Forbidden 90364367299 := block_square (r:=5) batchPrime90364367299 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block1886988139 : Forbidden 1886988139 := block_step batchPrime1886988139 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block5)
private theorem block202811971 : Forbidden 202811971 := block_square (r:=157) batchPrime202811971 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block251 : Forbidden 251 := block_residue (by norm_num1) (by decide) (by decide) (by decide)
private theorem block7179492717643 : Forbidden 7179492717643 := block_step batchPrime7179492717643 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block251)
private theorem block1733 : Forbidden 1733 := block_residue batchPrime1733 (by decide) (by decide) (by decide)
private theorem block3028112491 : Forbidden 3028112491 := block_step batchPrime3028112491 (by decide) (by decide) batchPrime1733 (by decide) (by decide) (@block1733)
private theorem block35500313 : Forbidden 35500313 := block_residue batchPrime35500313 (by decide) (by decide) (by decide)
private theorem block5254046323 : Forbidden 5254046323 := block_step batchPrime5254046323 (by decide) (by decide) batchPrime35500313 (by decide) (by decide) (@block35500313)
private theorem block16523186341369 : Forbidden 16523186341369 := block_step batchPrime16523186341369 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block5)
private theorem block6322401289 : Forbidden 6322401289 := block_step batchPrime6322401289 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block5)
private theorem block77500987 : Forbidden 77500987 := block_square (r:=61) batchPrime77500987 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block401413531 : Forbidden 401413531 := block_square (r:=13) batchPrime401413531 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block35911 : Forbidden 35911 := block_square (r:=67) batchPrime35911 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block346110217 : Forbidden 346110217 := block_step batchPrime346110217 (by decide) (by decide) batchPrime35911 (by decide) (by decide) (@block35911)
private theorem block1247258723 : Forbidden 1247258723 := block_residue batchPrime1247258723 (by decide) (by decide) (by decide)
private theorem block4989034891 : Forbidden 4989034891 := block_step batchPrime4989034891 (by decide) (by decide) batchPrime1247258723 (by decide) (by decide) (@block1247258723)
private theorem block1676221 : Forbidden 1676221 := block_square (r:=103) batchPrime1676221 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block113983027 : Forbidden 113983027 := block_step batchPrime113983027 (by decide) (by decide) batchPrime1676221 (by decide) (by decide) (@block1676221)
private theorem block101 : Forbidden 101 := block_residue (by norm_num1) (by decide) (by decide) (by decide)
private theorem block1911387427 : Forbidden 1911387427 := block_step batchPrime1911387427 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block101)
private theorem block99575300449 : Forbidden 99575300449 := block_square (r:=5) batchPrime99575300449 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block131034762139 : Forbidden 131034762139 := block_step batchPrime131034762139 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block5)
private theorem block272269267 : Forbidden 272269267 := block_square (r:=73) batchPrime272269267 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block305271403 : Forbidden 305271403 := block_square (r:=313) batchPrime305271403 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block189028564301 : Forbidden 189028564301 := block_residue batchPrime189028564301 (by decide) (by decide) (by decide)
private theorem block756114257203 : Forbidden 756114257203 := block_step batchPrime756114257203 (by decide) (by decide) batchPrime189028564301 (by decide) (by decide) (@block189028564301)
private theorem block2433037 : Forbidden 2433037 := block_square (r:=67) batchPrime2433037 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block4866073 : Forbidden 4866073 := block_step batchPrime4866073 (by decide) (by decide) batchPrime2433037 (by decide) (by decide) (@block2433037)
private theorem block330892963 : Forbidden 330892963 := block_step batchPrime330892963 (by decide) (by decide) batchPrime4866073 (by decide) (by decide) (@block4866073)
private theorem block663959 : Forbidden 663959 := block_residue batchPrime663959 (by decide) (by decide) (by decide)
private theorem block14707974618787 : Forbidden 14707974618787 := block_step batchPrime14707974618787 (by decide) (by decide) batchPrime663959 (by decide) (by decide) (@block663959)
private theorem block82696363369 : Forbidden 82696363369 := block_step batchPrime82696363369 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block5)
private theorem block5414263 : Forbidden 5414263 := block_square (r:=73) batchPrime5414263 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block368169883 : Forbidden 368169883 := block_step batchPrime368169883 (by decide) (by decide) batchPrime5414263 (by decide) (by decide) (@block5414263)
private theorem block2129 : Forbidden 2129 := block_residue batchPrime2129 (by decide) (by decide) (by decide)
private theorem block11236356430627 : Forbidden 11236356430627 := block_step batchPrime11236356430627 (by decide) (by decide) batchPrime2129 (by decide) (by decide) (@block2129)
private theorem block413332963 : Forbidden 413332963 := block_square (r:=211) batchPrime413332963 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block10082467 : Forbidden 10082467 := block_square (r:=73) batchPrime10082467 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block443628547 : Forbidden 443628547 := block_step batchPrime443628547 (by decide) (by decide) batchPrime10082467 (by decide) (by decide) (@block10082467)
private theorem block103372245241 : Forbidden 103372245241 := block_square (r:=7) batchPrime103372245241 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block206744490481 : Forbidden 206744490481 := block_step batchPrime206744490481 (by decide) (by decide) batchPrime103372245241 (by decide) (by decide) (@block103372245241)
private theorem block478833163 : Forbidden 478833163 := block_square (r:=61) batchPrime478833163 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (by decide)
private theorem block17065351 : Forbidden 17065351 := block_step batchPrime17065351 (by decide) (by decide) batchPrime3697 (by decide) (by decide) (@block3697)
private theorem block750875443 : Forbidden 750875443 := block_step batchPrime750875443 (by decide) (by decide) batchPrime17065351 (by decide) (by decide) (@block17065351)
private theorem block311 : Forbidden 311 := block_residue (by norm_num1) (by decide) (by decide) (by decide)
private theorem block6841 : Forbidden 6841 := block_step batchPrime6841 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block311)
private theorem block426069807481 : Forbidden 426069807481 := block_step batchPrime426069807481 (by decide) (by decide) batchPrime6841 (by decide) (by decide) (@block6841)
private theorem block5333 : Forbidden 5333 := block_residue batchPrime5333 (by decide) (by decide) (by decide)
private theorem block48242143866883 : Forbidden 48242143866883 := block_step batchPrime48242143866883 (by decide) (by decide) batchPrime5333 (by decide) (by decide) (@block5333)
private theorem block1225067 : Forbidden 1225067 := block_residue batchPrime1225067 (by decide) (by decide) (by decide)
private theorem block416445909495883 : Forbidden 416445909495883 := block_step batchPrime416445909495883 (by decide) (by decide) batchPrime1225067 (by decide) (by decide) (@block1225067)
private theorem block2213 : Forbidden 2213 := block_residue batchPrime2213 (by decide) (by decide) (by decide)
private theorem block4319607811 : Forbidden 4319607811 := block_step batchPrime4319607811 (by decide) (by decide) batchPrime2213 (by decide) (by decide) (@block2213)
private theorem block1139612804779 : Forbidden 1139612804779 := block_step batchPrime1139612804779 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@block5)
private theorem bad7207 : BadIndex 7207 := badIndex (q:=562147) batchPrime562147 (by decide) (power_div (fuel:=13) (by decide) (by decide) (by decide +kernel)) (@block562147)
private theorem bad442939 : BadIndex 442939 := badIndex (q:=970036411) batchPrime970036411 (by decide) (power_div (fuel:=19) (by decide) (by decide) (by decide +kernel)) (@block970036411)
private theorem bad489679 : BadIndex 489679 := badIndex (q:=14690371) batchPrime14690371 (by decide) (power_div (fuel:=19) (by decide) (by decide) (by decide +kernel)) (@block14690371)
private theorem bad501343 : BadIndex 501343 := badIndex (q:=12032233) batchPrime12032233 (by decide) (power_div (fuel:=19) (by decide) (by decide) (by decide +kernel)) (@block12032233)
private theorem bad574687 : BadIndex 574687 := badIndex (q:=30250374307) batchPrime30250374307 (by decide) (power_div (fuel:=20) (by decide) (by decide) (by decide +kernel)) (@block30250374307)
private theorem bad650227 : BadIndex 650227 := badIndex (q:=15605449) batchPrime15605449 (by decide) (power_div (fuel:=20) (by decide) (by decide) (by decide +kernel)) (@block15605449)
private theorem bad771691 : BadIndex 771691 := badIndex (q:=4259734321) batchPrime4259734321 (by decide) (power_div (fuel:=20) (by decide) (by decide) (by decide +kernel)) (@block4259734321)
private theorem bad870931 : BadIndex 870931 := badIndex (q:=5225587) batchPrime5225587 (by decide) (power_div (fuel:=20) (by decide) (by decide) (by decide +kernel)) (@block5225587)
private theorem bad907183 : BadIndex 907183 := badIndex (q:=326585881) batchPrime326585881 (by decide) (power_div (fuel:=20) (by decide) (by decide) (by decide +kernel)) (@block326585881)
private theorem bad967831 : BadIndex 967831 := badIndex (q:=29034931) batchPrime29034931 (by decide) (power_div (fuel:=20) (by decide) (by decide) (by decide +kernel)) (@block29034931)
private theorem bad1275133 : BadIndex 1275133 := badIndex (q:=145365163) batchPrime145365163 (by decide) (power_div (fuel:=21) (by decide) (by decide) (by decide +kernel)) (@block145365163)
private theorem bad1389073 : BadIndex 1389073 := badIndex_divisor (v:=6640869085817) (by decide) (power_div (fuel:=21) (by decide) (by decide) (by decide +kernel))
private theorem bad1454191 : BadIndex 1454191 := badIndex_divisor (v:=4676396142947) (by decide) (power_div (fuel:=21) (by decide) (by decide) (by decide +kernel))
private theorem bad1932367 : BadIndex 1932367 := badIndex (q:=11594203) batchPrime11594203 (by decide) (power_div (fuel:=21) (by decide) (by decide) (by decide +kernel)) (@block11594203)
private theorem bad2062429 : BadIndex 2062429 := badIndex (q:=6038792113) batchPrime6038792113 (by decide) (power_div (fuel:=21) (by decide) (by decide) (by decide +kernel)) (@block6038792113)
private theorem bad3931567 : BadIndex 3931567 := badIndex (q:=19343309641) batchPrime19343309641 (by decide) (power_div (fuel:=22) (by decide) (by decide) (by decide +kernel)) (@block19343309641)
private theorem bad4121311 : BadIndex 4121311 := badIndex (q:=2176052209) batchPrime2176052209 (by decide) (power_div (fuel:=22) (by decide) (by decide) (by decide +kernel)) (@block2176052209)
private theorem bad4230223 : BadIndex 4230223 := badIndex (q:=25381339) batchPrime25381339 (by decide) (power_div (fuel:=23) (by decide) (by decide) (by decide +kernel)) (@block25381339)
private theorem bad4492009 : BadIndex 4492009 := badIndex (q:=215616433) batchPrime215616433 (by decide) (power_div (fuel:=23) (by decide) (by decide) (by decide +kernel)) (@block215616433)
private theorem bad4711441 : BadIndex 4711441 := badIndex (q:=1156639919737) batchPrime1156639919737 (by decide) (power_div (fuel:=23) (by decide) (by decide) (by decide +kernel)) (@block1156639919737)
private theorem bad5177287 : BadIndex 5177287 := badIndex (q:=90364367299) batchPrime90364367299 (by decide) (power_div (fuel:=23) (by decide) (by decide) (by decide +kernel)) (@block90364367299)
private theorem bad6418327 : BadIndex 6418327 := badIndex (q:=1886988139) batchPrime1886988139 (by decide) (power_div (fuel:=23) (by decide) (by decide) (by decide +kernel)) (@block1886988139)
private theorem bad6760399 : BadIndex 6760399 := badIndex (q:=202811971) batchPrime202811971 (by decide) (power_div (fuel:=23) (by decide) (by decide) (by decide +kernel)) (@block202811971)
private theorem bad7655137 : BadIndex 7655137 := badIndex (q:=7179492717643) batchPrime7179492717643 (by decide) (power_div (fuel:=23) (by decide) (by decide) (by decide +kernel)) (@block7179492717643)
private theorem bad7688611 : BadIndex 7688611 := badIndex_divisor (v:=34225944129833) (by decide) (power_div (fuel:=23) (by decide) (by decide) (by decide +kernel))
private theorem bad7764391 : BadIndex 7764391 := badIndex (q:=3028112491) batchPrime3028112491 (by decide) (power_div (fuel:=23) (by decide) (by decide) (by decide +kernel)) (@block3028112491)
private theorem bad8953567 : BadIndex 8953567 := badIndex_divisor (v:=32640407569841) (by decide) (power_div (fuel:=24) (by decide) (by decide) (by decide +kernel))
private theorem bad9027571 : BadIndex 9027571 := badIndex (q:=5254046323) batchPrime5254046323 (by decide) (power_div (fuel:=24) (by decide) (by decide) (by decide +kernel)) (@block5254046323)
private theorem bad10252507 : BadIndex 10252507 := badIndex (q:=16523186341369) batchPrime16523186341369 (by decide) (power_div (fuel:=24) (by decide) (by decide) (by decide +kernel)) (@block16523186341369)
private theorem bad12544231 : BadIndex 12544231 := badIndex_divisor (v:=33789918363923) (by decide) (power_div (fuel:=24) (by decide) (by decide) (by decide +kernel))
private theorem bad12544447 : BadIndex 12544447 := badIndex (q:=6322401289) batchPrime6322401289 (by decide) (power_div (fuel:=24) (by decide) (by decide) (by decide +kernel)) (@block6322401289)
private theorem bad12916831 : BadIndex 12916831 := badIndex (q:=77500987) batchPrime77500987 (by decide) (power_div (fuel:=24) (by decide) (by decide) (by decide +kernel)) (@block77500987)
private theorem bad13380451 : BadIndex 13380451 := badIndex (q:=401413531) batchPrime401413531 (by decide) (power_div (fuel:=24) (by decide) (by decide) (by decide +kernel)) (@block401413531)
private theorem bad14421259 : BadIndex 14421259 := badIndex (q:=346110217) batchPrime346110217 (by decide) (power_div (fuel:=24) (by decide) (by decide) (by decide +kernel)) (@block346110217)
private theorem bad18477907 : BadIndex 18477907 := badIndex (q:=4989034891) batchPrime4989034891 (by decide) (power_div (fuel:=25) (by decide) (by decide) (by decide +kernel)) (@block4989034891)
private theorem bad18997171 : BadIndex 18997171 := badIndex (q:=113983027) batchPrime113983027 (by decide) (power_div (fuel:=25) (by decide) (by decide) (by decide +kernel)) (@block113983027)
private theorem bad23111383 : BadIndex 23111383 := badIndex_divisor (v:=38297225650577) (by decide) (power_div (fuel:=25) (by decide) (by decide) (by decide +kernel))
private theorem bad24504967 : BadIndex 24504967 := badIndex (q:=1911387427) batchPrime1911387427 (by decide) (power_div (fuel:=25) (by decide) (by decide) (by decide +kernel)) (@block1911387427)
private theorem bad26595967 : BadIndex 26595967 := badIndex (q:=99575300449) batchPrime99575300449 (by decide) (power_div (fuel:=25) (by decide) (by decide) (by decide +kernel)) (@block99575300449)
private theorem bad42905947 : BadIndex 42905947 := badIndex (q:=131034762139) batchPrime131034762139 (by decide) (power_div (fuel:=26) (by decide) (by decide) (by decide +kernel)) (@block131034762139)
private theorem bad43239169 : BadIndex 43239169 := badIndex_divisor (v:=119110160539259) (by decide) (power_div (fuel:=26) (by decide) (by decide) (by decide +kernel))
private theorem bad45378211 : BadIndex 45378211 := badIndex (q:=272269267) batchPrime272269267 (by decide) (power_div (fuel:=26) (by decide) (by decide) (by decide +kernel)) (@block272269267)
private theorem bad50878567 : BadIndex 50878567 := badIndex (q:=305271403) batchPrime305271403 (by decide) (power_div (fuel:=26) (by decide) (by decide) (by decide +kernel)) (@block305271403)
private theorem bad53831287 : BadIndex 53831287 := badIndex (q:=756114257203) batchPrime756114257203 (by decide) (power_div (fuel:=26) (by decide) (by decide) (by decide +kernel)) (@block756114257203)
private theorem bad55148827 : BadIndex 55148827 := badIndex (q:=330892963) batchPrime330892963 (by decide) (power_div (fuel:=26) (by decide) (by decide) (by decide +kernel)) (@block330892963)
private theorem bad55233751 : BadIndex 55233751 := badIndex (q:=14707974618787) batchPrime14707974618787 (by decide) (power_div (fuel:=26) (by decide) (by decide) (by decide +kernel)) (@block14707974618787)
private theorem bad56486587 : BadIndex 56486587 := badIndex (q:=82696363369) batchPrime82696363369 (by decide) (power_div (fuel:=26) (by decide) (by decide) (by decide +kernel)) (@block82696363369)
private theorem bad61361647 : BadIndex 61361647 := badIndex (q:=368169883) batchPrime368169883 (by decide) (power_div (fuel:=26) (by decide) (by decide) (by decide +kernel)) (@block368169883)
private theorem bad68465107 : BadIndex 68465107 := badIndex (q:=11236356430627) batchPrime11236356430627 (by decide) (power_div (fuel:=27) (by decide) (by decide) (by decide +kernel)) (@block11236356430627)
private theorem bad68888827 : BadIndex 68888827 := badIndex (q:=413332963) batchPrime413332963 (by decide) (power_div (fuel:=27) (by decide) (by decide) (by decide +kernel)) (@block413332963)
private theorem bad73938091 : BadIndex 73938091 := badIndex (q:=443628547) batchPrime443628547 (by decide) (power_div (fuel:=27) (by decide) (by decide) (by decide +kernel)) (@block443628547)
private theorem bad78312307 : BadIndex 78312307 := badIndex (q:=206744490481) batchPrime206744490481 (by decide) (power_div (fuel:=27) (by decide) (by decide) (by decide +kernel)) (@block206744490481)
private theorem bad79805527 : BadIndex 79805527 := badIndex (q:=478833163) batchPrime478833163 (by decide) (power_div (fuel:=27) (by decide) (by decide) (by decide +kernel)) (@block478833163)
private theorem bad125145907 : BadIndex 125145907 := badIndex (q:=750875443) batchPrime750875443 (by decide) (power_div (fuel:=27) (by decide) (by decide) (by decide +kernel)) (@block750875443)
private theorem bad127339327 : BadIndex 127339327 := badIndex_divisor (v:=158910056985803) (by decide) (power_div (fuel:=27) (by decide) (by decide) (by decide +kernel))
private theorem bad131503027 : BadIndex 131503027 := badIndex (q:=426069807481) batchPrime426069807481 (by decide) (power_div (fuel:=27) (by decide) (by decide) (by decide +kernel)) (@block426069807481)
private theorem bad132971227 : BadIndex 132971227 := badIndex_divisor (v:=295297182072521) (by decide) (power_div (fuel:=27) (by decide) (by decide) (by decide +kernel))
private theorem bad134857807 : BadIndex 134857807 := badIndex (q:=48242143866883) batchPrime48242143866883 (by decide) (power_div (fuel:=28) (by decide) (by decide) (by decide +kernel)) (@block48242143866883)
private theorem bad138654187 : BadIndex 138654187 := badIndex (q:=416445909495883) batchPrime416445909495883 (by decide) (power_div (fuel:=28) (by decide) (by decide) (by decide +kernel)) (@block416445909495883)
private theorem bad143986927 : BadIndex 143986927 := badIndex (q:=4319607811) batchPrime4319607811 (by decide) (power_div (fuel:=28) (by decide) (by decide) (by decide +kernel)) (@block4319607811)
private theorem bad151584571 : BadIndex 151584571 := badIndex (q:=1139612804779) batchPrime1139612804779 (by decide) (power_div (fuel:=28) (by decide) (by decide) (by decide +kernel)) (@block1139612804779)
def further : List ℕ := [7207,442939,489679,501343,574687,650227,771691,870931,907183,967831,1275133,1389073,1454191,1932367,2062429,3931567,4121311,4230223,4492009,4711441,5177287,6418327,6760399,7655137,7688611,7764391,8953567,9027571,10252507,12544231,12544447,12916831,13380451,14421259,18477907,18997171,23111383,24504967,26595967,42905947,43239169,45378211,50878567,53831287,55148827,55233751,56486587,61361647,68465107,68888827,73938091,78312307,79805527,125145907,127339327,131503027,132971227,134857807,138654187,143986927,151584571]
private theorem extra {d : ℕ} (mem : d∈further) : BadIndex d := by
  simp only [further,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact @bad7207
  · exact @bad442939
  · exact @bad489679
  · exact @bad501343
  · exact @bad574687
  · exact @bad650227
  · exact @bad771691
  · exact @bad870931
  · exact @bad907183
  · exact @bad967831
  · exact @bad1275133
  · exact @bad1389073
  · exact @bad1454191
  · exact @bad1932367
  · exact @bad2062429
  · exact @bad3931567
  · exact @bad4121311
  · exact @bad4230223
  · exact @bad4492009
  · exact @bad4711441
  · exact @bad5177287
  · exact @bad6418327
  · exact @bad6760399
  · exact @bad7655137
  · exact @bad7688611
  · exact @bad7764391
  · exact @bad8953567
  · exact @bad9027571
  · exact @bad10252507
  · exact @bad12544231
  · exact @bad12544447
  · exact @bad12916831
  · exact @bad13380451
  · exact @bad14421259
  · exact @bad18477907
  · exact @bad18997171
  · exact @bad23111383
  · exact @bad24504967
  · exact @bad26595967
  · exact @bad42905947
  · exact @bad43239169
  · exact @bad45378211
  · exact @bad50878567
  · exact @bad53831287
  · exact @bad55148827
  · exact @bad55233751
  · exact @bad56486587
  · exact @bad61361647
  · exact @bad68465107
  · exact @bad68888827
  · exact @bad73938091
  · exact @bad78312307
  · exact @bad79805527
  · exact @bad125145907
  · exact @bad127339327
  · exact @bad131503027
  · exact @bad132971227
  · exact @bad134857807
  · exact @bad138654187
  · exact @bad143986927
  · exact @bad151584571
def excluded := FiveBothExclusions.forbidden ++ further
theorem exclude {d : ℕ} (h : d∈excluded) : BadIndex d := by
  intro n S D
  rcases List.mem_append.mp h with m|m
  · exact FiveBothExclusions.exclude m D
  · exact extra m D
theorem size : excluded.length=128 ∧ excluded.Nodup := by decide +kernel
end FiveBothFurtherExclusions
#print axioms FiveBothFurtherExclusions.exclude
#print axioms FiveBothFurtherExclusions.size
