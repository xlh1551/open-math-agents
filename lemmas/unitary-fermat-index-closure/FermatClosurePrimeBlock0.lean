import FermatClosureLucas
namespace FermatIndexClosure
theorem prime65537 : Nat.Prime 65537 := by
  apply prime_certificate (a:=3) (fuel:=17) (fs:=[(2,16)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact (by norm_num)
theorem prime274177 : Nat.Prime 274177 := by
  apply prime_certificate (a:=5) (fuel:=19) (fs:=[(2,8),(3,2),(7,1),(17,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime137089 : Nat.Prime 137089 := by
  apply prime_certificate (a:=11) (fuel:=18) (fs:=[(2,7),(3,2),(7,1),(17,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime12497 : Nat.Prime 12497 := by
  apply prime_certificate (a:=3) (fuel:=14) (fs:=[(2,4),(11,1),(71,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime6939437 : Nat.Prime 6939437 := by
  apply prime_certificate (a:=2) (fuel:=23) (fs:=[(2,2),(7,1),(139,1),(1783,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime55515497 : Nat.Prime 55515497 := by
  apply prime_certificate (a:=3) (fuel:=26) (fs:=[(2,3),(6939437,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact prime6939437
theorem prime733803839347 : Nat.Prime 733803839347 := by
  apply prime_certificate (a:=2) (fuel:=40) (fs:=[(2,1),(3,1),(2203,1),(55515497,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime55515497
theorem prime5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply prime_certificate (a:=21) (fuel:=73) (fs:=[(2,9),(3,5),(5,1),(12497,1),(733803839347,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime12497
  · exact prime733803839347
theorem prime6761 : Nat.Prime 6761 := by
  apply prime_certificate (a:=3) (fuel:=13) (fs:=[(2,3),(5,1),(13,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime933019 : Nat.Prime 933019 := by
  apply prime_certificate (a:=3) (fuel:=20) (fs:=[(2,1),(3,1),(23,1),(6761,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime6761
theorem prime39929 : Nat.Prime 39929 := by
  apply prime_certificate (a:=3) (fuel:=16) (fs:=[(2,3),(7,1),(23,1),(31,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime1677019 : Nat.Prime 1677019 := by
  apply prime_certificate (a:=2) (fuel:=21) (fs:=[(2,1),(3,1),(7,1),(39929,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime39929
end FermatIndexClosure
