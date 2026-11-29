import FiveNoFivePrimes1
namespace FiveNoFive
theorem cert232073 : Nat.Prime 232073 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=18) (fs:=[(2,3),(29009,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cert29009
theorem cert31129845205681 : Nat.Prime 31129845205681 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=45) (fs:=[(2,4),(3,3),(5,1),(13,1),(17,1),(281,1),(232073,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert232073
theorem cert5743 : Nat.Prime 5743 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=13) (fs:=[(2,1),(3,2),(11,1),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert1753 : Nat.Prime 1753 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=11) (fs:=[(2,3),(3,1),(73,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert136593761 : Nat.Prime 136593761 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=28) (fs:=[(2,5),(5,1),(487,1),(1753,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1753
theorem cert72577 : Nat.Prime 72577 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=17) (fs:=[(2,7),(3,4),(7,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert3299 : Nat.Prime 3299 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,1),(17,1),(97,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert36353 : Nat.Prime 36353 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,9),(71,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert25601 : Nat.Prime 25601 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=15) (fs:=[(2,10),(5,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert786433 : Nat.Prime 786433 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=20) (fs:=[(2,18),(3,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert35747 : Nat.Prime 35747 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=16) (fs:=[(2,1),(61,1),(293,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert3121 : Nat.Prime 3121 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=12) (fs:=[(2,4),(3,1),(5,1),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert1097 : Nat.Prime 1097 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,3),(137,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert863 : Nat.Prime 863 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=10) (fs:=[(2,1),(431,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert1021793 : Nat.Prime 1021793 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=20) (fs:=[(2,5),(37,1),(863,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert863
theorem cert1652737 : Nat.Prime 1652737 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=21) (fs:=[(2,11),(3,1),(269,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert2731 : Nat.Prime 2731 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=12) (fs:=[(2,1),(3,1),(5,1),(7,1),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert683 : Nat.Prime 683 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=10) (fs:=[(2,1),(11,1),(31,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert174763 : Nat.Prime 174763 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=18) (fs:=[(2,1),(3,2),(7,1),(19,1),(73,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert43691 : Nat.Prime 43691 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=16) (fs:=[(2,1),(5,1),(17,1),(257,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert877 : Nat.Prime 877 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,2),(3,1),(73,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert967 : Nat.Prime 967 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=10) (fs:=[(2,1),(3,1),(7,1),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert440953 : Nat.Prime 440953 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=19) (fs:=[(2,3),(3,1),(19,1),(967,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert967
theorem cert1531 : Nat.Prime 1531 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,1),(3,2),(5,1),(17,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert9187 : Nat.Prime 9187 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,1),(3,1),(1531,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1531
theorem cert2297 : Nat.Prime 2297 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=12) (fs:=[(2,3),(7,1),(41,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert1567 : Nat.Prime 1567 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,3),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert9403 : Nat.Prime 9403 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,1),(3,1),(1567,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1567
theorem cert2351 : Nat.Prime 2351 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=12) (fs:=[(2,1),(5,2),(47,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert1579 : Nat.Prime 1579 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,1),(263,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert34739 : Nat.Prime 34739 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=16) (fs:=[(2,1),(11,1),(1579,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1579
theorem cert1609 : Nat.Prime 1609 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=11) (fs:=[(2,3),(3,1),(67,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert16091 : Nat.Prime 16091 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=14) (fs:=[(2,1),(5,1),(1609,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1609
theorem cert1621 : Nat.Prime 1621 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,2),(3,4),(5,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert29179 : Nat.Prime 29179 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=15) (fs:=[(2,1),(3,2),(1621,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1621
end FiveNoFive
