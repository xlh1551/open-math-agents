import FermatClosurePrimeBlock0
namespace FermatIndexClosure
theorem prime324942424281449593 : Nat.Prime 324942424281449593 := by
  apply prime_certificate (a:=5) (fuel:=59) (fs:=[(2,3),(3,1),(17,1),(509,1),(933019,1),(1677019,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime933019
  · exact prime1677019
theorem prime407477800048937789623 : Nat.Prime 407477800048937789623 := by
  apply prime_certificate (a:=3) (fuel:=69) (fs:=[(2,1),(3,1),(11,1),(19,1),(324942424281449593,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime324942424281449593
theorem prime16747 : Nat.Prime 16747 := by
  apply prime_certificate (a:=2) (fuel:=15) (fs:=[(2,1),(3,1),(2791,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime3853149761 : Nat.Prime 3853149761 := by
  apply prime_certificate (a:=6) (fuel:=32) (fs:=[(2,6),(5,1),(719,1),(16747,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime16747
theorem prime1238926361552897 : Nat.Prime 1238926361552897 := by
  apply prime_certificate (a:=3) (fuel:=51) (fs:=[(2,11),(157,1),(3853149761,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime3853149761
theorem prime18773 : Nat.Prime 18773 := by
  apply prime_certificate (a:=2) (fuel:=15) (fs:=[(2,2),(13,1),(19,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime75403 : Nat.Prime 75403 := by
  apply prime_certificate (a:=3) (fuel:=17) (fs:=[(2,1),(3,2),(59,1),(71,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime611065913 : Nat.Prime 611065913 := by
  apply prime_certificate (a:=3) (fuel:=30) (fs:=[(2,3),(1013,1),(75403,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime75403
theorem prime206487726925483 : Nat.Prime 206487726925483 := by
  apply prime_certificate (a:=2) (fuel:=48) (fs:=[(2,1),(3,2),(18773,1),(611065913,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime18773
  · exact prime611065913
theorem prime2424833 : Nat.Prime 2424833 := by
  apply prime_certificate (a:=3) (fuel:=22) (fs:=[(2,16),(37,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime11131 : Nat.Prime 11131 := by
  apply prime_certificate (a:=2) (fuel:=14) (fs:=[(2,1),(3,1),(5,1),(7,1),(53,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime45592577 : Nat.Prime 45592577 := by
  apply prime_certificate (a:=3) (fuel:=26) (fs:=[(2,12),(11131,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact prime11131
end FermatIndexClosure
