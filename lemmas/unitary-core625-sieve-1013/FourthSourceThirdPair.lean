import UnitaryFourthFreeContext
namespace UnitaryFourthFree.Frontier.third_pair
open UnitaryFourthFree
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
theorem c0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,11,7,3,79,157,313] [13,19,5] 17) : False :=
  sound C (.W 33 [3] (.B 43 (.B 61 (.W 65 [3,5,7] (.B 127 (.W 129 [3,5,11] (.B 139 (.W 257 [3,11] .L) (.B 199 (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L))))) (.W 129 [3,5,11] (.B 139 (.W 257 [3] .L) (.B 199 (.B 223 (.W 257 [3] .L) (.W 257 [3] .L)) (.B 223 (.W 257 [3] .L) (.W 257 [3] .L))))))) (.W 65 [3,5,7] (.B 127 (.W 129 [3,5] (.B 139 (.W 257 [3,11,13] .L) (.B 199 (.B 223 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L)) (.B 223 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L))))) (.W 129 [3,5] (.B 139 .L (.B 199 .L (.B 223 (.W 257 [3,13] .L) (.W 257 [3,13] .L)))))))) (.B 61 (.W 65 [3,5,7] (.B 109 (.B 127 (.W 129 [3,11] (.B 139 (.W 257 [3,7,11] .L) (.B 223 (.W 257 [3,7,11] .L) (.W 257 [3,7,11] .L)))) (.W 129 [3,11] .L)) (.B 127 (.W 129 [3,11] (.B 139 (.W 257 [3,5,11] .L) (.B 199 (.B 223 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 223 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))))) (.W 129 [3,11] .L)))) (.W 65 [3,5,7] (.B 109 (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)) (.B 127 (.W 129 [3] (.B 139 .L (.B 199 .L (.B 223 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))))) (.W 129 [3] .L))))))) _ _ _ (by decide +kernel) hs
theorem c1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [11,7,3,79,157,313] [31,13,19,5] 17) : False :=
  sound C (.W 33 [3] (.B 43 (.W 65 [3,5,7] (.B 127 (.W 129 [3,5] .L) (.W 129 [3,5] .L))) (.W 65 [3,5,7] (.B 109 (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)) (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))))) _ _ _ (by decide +kernel) hs
theorem c2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [11,13,19,5] 9) : False :=
  sound C (.W 17 [3] (.B 23 (.B 31 (.W 33 [3] (.B 61 (.W 65 [3,5,7] (.B 127 (.W 129 [3,7,11] .L) (.W 129 [3,7,11] .L))) (.W 65 [3,5,7] (.B 127 (.W 129 [3,7] .L) (.W 129 [3,7] .L))))) (.W 33 [3] (.W 65 [3,5,7] .L))) (.B 29 (.B 31 (.W 33 [3] (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,5,11] .L) (.W 129 [3,5,11] .L))) (.W 65 [3,5] (.B 127 (.W 129 [3,5] .L) (.W 129 [3,5] .L))))) (.W 33 [3] (.W 65 [3,5] .L))) (.B 31 (.W 33 [3] (.B 41 (.B 61 (.W 65 [3,7] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,7] .L)) (.B 47 (.B 61 (.W 65 [3,5,7] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,5,7] (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.B 59 (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,5] .L)) (.B 61 (.W 65 [3,5,7] (.B 83 .L (.B 127 (.W 129 [3,5,7,11] .L) (.W 129 [3,5,7,11] .L)))) (.W 65 [3,5,7] .L)))))) (.W 33 [3] (.B 41 (.W 65 [3,7] .L) (.B 47 (.W 65 [3,5,7] .L) (.B 59 (.W 65 [3,5] .L) (.W 65 [3,5,7] .L))))))))) _ _ _ (by decide +kernel) hs
theorem c3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [7,13,19,5] 5) : False :=
  sound C (.W 9 [] (.B 11 (.W 17 [3] (.B 31 (.W 33 [3] (.B 43 (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L)) (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L)))) (.W 33 [3] (.B 43 (.W 65 [3,7] .L) (.W 65 [3,7] .L))))) (.W 17 [3] (.B 23 (.B 31 (.W 33 [] (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L))) (.W 33 [] .L)) (.B 29 (.B 31 (.W 33 [] .L) (.W 33 [] .L)) (.B 31 (.W 33 [] (.B 47 (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L)) (.B 59 .L (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L))))) (.W 33 [] .L))))))) _ _ _ (by decide +kernel) hs
theorem c4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [79,157,313] [3,13,19,5] 3) : False :=
  sound C (.W 5 [] (.B 7 (.W 9 [] (.W 17 [3] (.B 31 (.W 33 [3] .L) (.W 33 [3] .L)))) (.W 9 [] (.W 17 [3] .L)))) _ _ _ (by decide +kernel) hs
private theorem glue0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [11,7,3,79,157,313] [13,19,5] 17) : False := by
  by_cases h : 31 ∈ P
  · exact c0 C (incl hs h (by decide))
  · exact c1 C (excl hs h)
private theorem glue1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [11,7,3,79,157,313] [13,19,5] 9) : False := by
  exact glue0 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [13,19,5] 9) : False := by
  by_cases h : 11 ∈ P
  · exact glue1 C (incl hs h (by decide))
  · exact c2 C (excl hs h)
private theorem glue3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [13,19,5] 5) : False := by
  exact glue2 C (extend (F := []) C hs (by decide +kernel))
private theorem glue4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [13,19,5] 5) : False := by
  by_cases h : 7 ∈ P
  · exact glue3 C (incl hs h (by decide))
  · exact c3 C (excl hs h)
private theorem glue5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [13,19,5] 3) : False := by
  exact glue4 C (extend (F := []) C hs (by decide +kernel))
private theorem glue6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [79,157,313] [13,19,5] 3) : False := by
  by_cases h : 3 ∈ P
  · exact glue5 C (incl hs h (by decide))
  · exact c4 C (excl hs h)
theorem kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (no13 : 13 ∉ P) (no19 : 19 ∉ P) : False := by
  apply glue6 C
  obtain ⟨a,b,c⟩ := initial C
  refine ⟨?_,by decide,?_,?_⟩
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  · intro p hp hlt
    have := (C.hP p hp).1.two_le
    have := (C.hP p hp).2
    omega
#print axioms kill
end UnitaryFourthFree.Frontier.third_pair
