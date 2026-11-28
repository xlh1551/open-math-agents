import FermatClosurePrimeBlock24
namespace FermatIndexClosure
theorem prime643620696810643 : Nat.Prime 643620696810643 := by
  apply prime_certificate (a:=2) (fuel:=50) (fs:=[(2,1),(3,2),(127,1),(50153,1),(5613799,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime50153
  · exact prime5613799
theorem prime8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  apply prime_certificate (a:=10) (fuel:=73) (fs:=[(2,3),(3,2),(188107,1),(643620696810643,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime188107
  · exact prime643620696810643
theorem prime116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  apply prime_certificate (a:=5) (fuel:=177) (fs:=[(2,16),(3,3),(9959563,1),(761145015334071629,1),(8717008205877092841673,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime9959563
  · exact prime761145015334071629
  · exact prime8717008205877092841673
theorem prime845309 : Nat.Prime 845309 := by
  apply prime_certificate (a:=2) (fuel:=20) (fs:=[(2,2),(17,1),(31,1),(401,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime9661881871 : Nat.Prime 9661881871 := by
  apply prime_certificate (a:=11) (fuel:=34) (fs:=[(2,1),(3,2),(5,1),(127,1),(845309,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime845309
theorem prime2821517 : Nat.Prime 2821517 := by
  apply prime_certificate (a:=2) (fuel:=22) (fs:=[(2,2),(449,1),(1571,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime31065037602817 : Nat.Prime 31065037602817 := by
  apply prime_certificate (a:=5) (fuel:=45) (fs:=[(2,19),(3,1),(7,1),(2821517,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime2821517
theorem prime10487 : Nat.Prime 10487 := by
  apply prime_certificate (a:=5) (fuel:=14) (fs:=[(2,1),(7,2),(107,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime2252461 : Nat.Prime 2252461 := by
  apply prime_certificate (a:=2) (fuel:=22) (fs:=[(2,2),(3,1),(5,1),(7,1),(31,1),(173,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime295319 : Nat.Prime 295319 := by
  apply prime_certificate (a:=13) (fuel:=19) (fs:=[(2,1),(149,1),(991,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
theorem prime1045429261 : Nat.Prime 1045429261 := by
  apply prime_certificate (a:=6) (fuel:=30) (fs:=[(2,2),(3,1),(5,1),(59,1),(295319,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime295319
theorem prime15377 : Nat.Prime 15377 := by
  apply prime_certificate (a:=3) (fuel:=14) (fs:=[(2,4),(31,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num)
  · exact (by norm_num)
end FermatIndexClosure
