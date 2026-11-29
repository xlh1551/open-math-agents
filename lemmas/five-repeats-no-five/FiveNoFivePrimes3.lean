import FiveNoFivePrimes2
namespace FiveNoFive
theorem cert1627 : Nat.Prime 1627 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,1),(271,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert1978433 : Nat.Prime 1978433 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=21) (fs:=[(2,6),(19,1),(1627,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1627
theorem cert1669 : Nat.Prime 1669 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,2),(3,1),(139,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert16691 : Nat.Prime 16691 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=15) (fs:=[(2,1),(5,1),(1669,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1669
theorem cert1699 : Nat.Prime 1699 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,1),(283,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert118931 : Nat.Prime 118931 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=17) (fs:=[(2,1),(5,1),(7,1),(1699,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1699
theorem cert1789 : Nat.Prime 1789 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=11) (fs:=[(2,2),(3,1),(149,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert42937 : Nat.Prime 42937 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=16) (fs:=[(2,3),(3,1),(1789,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1789
theorem cert3067 : Nat.Prime 3067 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,1),(3,1),(7,1),(73,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert1933 : Nat.Prime 1933 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=11) (fs:=[(2,2),(3,1),(7,1),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert278353 : Nat.Prime 278353 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=19) (fs:=[(2,4),(3,2),(1933,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1933
theorem cert139177 : Nat.Prime 139177 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=18) (fs:=[(2,3),(3,2),(1933,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert1933
theorem cert2029 : Nat.Prime 2029 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,2),(3,1),(13,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert961747 : Nat.Prime 961747 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=20) (fs:=[(2,1),(3,1),(79,1),(2029,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2029
theorem cert240437 : Nat.Prime 240437 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=18) (fs:=[(2,2),(7,1),(31,1),(277,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert2203 : Nat.Prime 2203 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=12) (fs:=[(2,1),(3,1),(367,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert13219 : Nat.Prime 13219 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,1),(3,1),(2203,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2203
theorem cert2221 : Nat.Prime 2221 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=12) (fs:=[(2,2),(3,1),(5,1),(37,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert39979 : Nat.Prime 39979 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,1),(3,2),(2221,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2221
theorem cert2239 : Nat.Prime 2239 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=12) (fs:=[(2,1),(3,1),(373,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert107473 : Nat.Prime 107473 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=17) (fs:=[(2,4),(3,1),(2239,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2239
theorem cert2251 : Nat.Prime 2251 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=12) (fs:=[(2,1),(3,2),(5,3)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert36017 : Nat.Prime 36017 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,4),(2251,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact cert2251
theorem cert2281 : Nat.Prime 2281 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=12) (fs:=[(2,3),(3,1),(5,1),(19,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert22811 : Nat.Prime 22811 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=15) (fs:=[(2,1),(5,1),(2281,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2281
theorem cert2341 : Nat.Prime 2341 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=12) (fs:=[(2,2),(3,2),(5,1),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert98323 : Nat.Prime 98323 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=17) (fs:=[(2,1),(3,1),(7,1),(2341,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2341
theorem cert2347 : Nat.Prime 2347 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=12) (fs:=[(2,1),(3,1),(17,1),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert14083 : Nat.Prime 14083 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,1),(3,1),(2347,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2347
theorem cert503 : Nat.Prime 503 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=9) (fs:=[(2,1),(251,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert2377 : Nat.Prime 2377 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=12) (fs:=[(2,3),(3,3),(11,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert137867 : Nat.Prime 137867 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=18) (fs:=[(2,1),(29,1),(2377,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2377
theorem cert2551 : Nat.Prime 2551 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=12) (fs:=[(2,1),(3,1),(5,2),(17,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem cert15307 : Nat.Prime 15307 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,1),(3,1),(2551,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact cert2551
theorem cert2689 : Nat.Prime 2689 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=12) (fs:=[(2,7),(3,1),(7,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
end FiveNoFive
