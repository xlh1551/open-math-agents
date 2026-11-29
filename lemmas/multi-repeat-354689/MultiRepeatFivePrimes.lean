import FermatClosureLucas
namespace MultiRepeat
set_option maxRecDepth 16000
theorem prime116707 : Nat.Prime 116707 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=17) (fs:=[(2,1),(3,1),(53,1),(367,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
theorem prime213287 : Nat.Prime 213287 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=18) (fs:=[(2,1),(47,1),(2269,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
theorem prime227671 : Nat.Prime 227671 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=18) (fs:=[(2,1),(3,1),(5,1),(7589,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
theorem prime354689 : Nat.Prime 354689 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=19) (fs:=[(2,7),(17,1),(163,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
theorem prime455341 : Nat.Prime 455341 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=19) (fs:=[(2,2),(3,1),(5,1),(7589,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
theorem prime1205951 : Nat.Prime 1205951 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=21) (fs:=[(2,1),(5,2),(89,1),(271,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
theorem prime3161749 : Nat.Prime 3161749 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=22) (fs:=[(2,2),(3,1),(173,1),(1523,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
theorem prime163170719 : Nat.Prime 163170719 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=28) (fs:=[(2,1),(131,1),(389,1),(1601,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
theorem prime1331799408479 : Nat.Prime 1331799408479 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=41) (fs:=[(2,1),(7,1),(11,1),(53,1),(163170719,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime163170719
theorem prime2879347902817 : Nat.Prime 2879347902817 := by
  apply FermatIndexClosure.prime_certificate (a:=15) (fuel:=42) (fs:=[(2,5),(3,1),(7,1),(11,1),(17,1),(19,1),(1205951,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1205951
theorem prime399861369113347 : Nat.Prime 399861369113347 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=49) (fs:=[(2,1),(3,2),(7,2),(29,2),(31,1),(149,1),(116707,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime116707
theorem prime65648915359956289 : Nat.Prime 65648915359956289 := by
  apply FermatIndexClosure.prime_certificate (a:=23) (fuel:=56) (fs:=[(2,6),(3,2),(113,1),(647,1),(7309,1),(213287,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime213287
theorem prime213046137463591281601 : Nat.Prime 213046137463591281601 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=68) (fs:=[(2,6),(3,2),(5,2),(37,1),(399861369113347,1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime399861369113347
#print axioms prime65648915359956289
#print axioms prime213046137463591281601
end MultiRepeat
