import FermatClosurePrimeBlock36
namespace FermatIndexClosure
theorem prime57223 : Nat.Prime 57223 := by
  apply prime_certificate (a:=3) (fuel:=16) (fs:=[(2,1),(3,2),(11,1),(17,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime52795084261 : Nat.Prime 52795084261 := by
  apply prime_certificate (a:=11) (fuel:=36) (fs:=[(2,2),(3,1),(5,1),(15377,1),(57223,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime15377
  · exact prime57223
theorem prime64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 := by
  apply prime_certificate (a:=3) (fuel:=116) (fs:=[(2,24),(31,1),(2252461,1),(1045429261,1),(52795084261,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime2252461
  · exact prime1045429261
  · exact prime52795084261
theorem prime291271 : Nat.Prime 291271 := by
  apply prime_certificate (a:=15) (fuel:=19) (fs:=[(2,1),(3,1),(5,1),(7,1),(19,1),(73,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime3495253 : Nat.Prime 3495253 := by
  apply prime_certificate (a:=2) (fuel:=22) (fs:=[(2,2),(3,1),(291271,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime291271
theorem prime13981013 : Nat.Prime 13981013 := by
  apply prime_certificate (a:=2) (fuel:=24) (fs:=[(2,2),(3495253,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact prime3495253
theorem prime27962027 : Nat.Prime 27962027 := by
  apply prime_certificate (a:=2) (fuel:=25) (fs:=[(2,1),(13981013,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact prime13981013
theorem prime204393464266227713 : Nat.Prime 204393464266227713 := by
  apply prime_certificate (a:=3) (fuel:=58) (fs:=[(2,27),(7,2),(131,2),(1811,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime6389 : Nat.Prime 6389 := by
  apply prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(1597,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime27536591 : Nat.Prime 27536591 := by
  apply prime_certificate (a:=11) (fuel:=25) (fs:=[(2,1),(5,1),(431,1),(6389,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime6389
theorem prime12810187352747 : Nat.Prime 12810187352747 := by
  apply prime_certificate (a:=2) (fuel:=44) (fs:=[(2,1),(7,2),(47,1),(101,1),(27536591,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime27536591
theorem prime274069 : Nat.Prime 274069 := by
  apply prime_certificate (a:=2) (fuel:=19) (fs:=[(2,2),(3,2),(23,1),(331,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
end FermatIndexClosure
