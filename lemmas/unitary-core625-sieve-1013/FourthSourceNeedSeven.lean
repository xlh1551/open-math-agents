import UnitaryFourthFreeContext
namespace UnitaryFourthFree.Frontier.need_seven
open UnitaryFourthFree
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
theorem c0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [11,3,79,157,313] [7,5] 9) : False :=
  sound C (.W 17 [3] (.B 19 (.B 31 (.W 33 [3] (.B 37 (.B 43 (.B 61 (.W 65 [3] (.B 73 (.B 127 (.W 129 [5,11] .L) (.W 129 [5,11] .L)) (.B 127 (.W 129 [5,11] .L) (.W 129 [5,11] .L)))) (.W 65 [3] (.B 73 (.B 127 (.W 129 [3,5] .L) (.W 129 [3,5] .L)) (.B 127 (.W 129 [3,5] .L) (.W 129 [3,5] .L))))) (.B 61 (.W 65 [3] (.B 73 (.B 109 (.B 127 (.W 129 [11] .L) (.W 129 [11] .L)) (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.B 109 .L (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))))) (.W 65 [3] (.B 73 (.B 109 .L (.B 127 (.W 129 [3] .L) (.W 129 [3] .L))) (.B 109 .L (.B 127 (.W 129 [3] .L) (.W 129 [3] .L))))))) (.B 43 (.B 61 (.W 65 [3] (.B 127 (.W 129 [3,5,11] .L) (.W 129 [3,5,11] .L))) (.W 65 [3] .L)) (.B 61 (.W 65 [3] .L) (.W 65 [3] .L))))) (.W 33 [3] (.B 37 (.B 43 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 43 (.W 65 [3] .L) (.W 65 [3] .L))))) (.B 31 (.W 33 [3] (.B 43 (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L)) (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L)))) (.W 33 [3] (.B 43 (.W 65 [3,7] .L) (.W 65 [3,7] .L)))))) _ _ _ (by decide +kernel) hs
theorem c1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [11,7,5] 9) : False :=
  sound C (.W 17 [3] (.B 19 (.B 23 (.B 31 (.W 33 [] (.B 37 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)))) (.W 33 [] (.B 37 (.W 65 [3] .L) (.W 65 [3] .L)))) (.B 29 (.B 31 (.W 33 [] (.B 37 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)))) (.W 33 [] .L)) (.B 31 (.W 33 [] (.B 37 (.B 47 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 59 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)))) (.B 47 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 59 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)))))) (.W 33 [] .L)))) (.B 23 (.B 31 (.W 33 [] (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L))) (.W 33 [] .L)) (.B 29 (.B 31 (.W 33 [] .L) (.W 33 [] .L)) (.B 31 (.W 33 [] (.B 47 (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L)) (.B 59 .L (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L))))) (.W 33 [] .L)))))) _ _ _ (by decide +kernel) hs
theorem c2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [79,157,313] [3,7,5] 3) : False :=
  sound C (.W 5 [] (.W 9 [] (.W 17 [3] .L))) _ _ _ (by decide +kernel) hs
private theorem glue0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [7,5] 9) : False := by
  by_cases h : 11 ∈ P
  · exact c0 C (incl hs h (by decide))
  · exact c1 C (excl hs h)
private theorem glue1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [7,5] 5) : False := by
  exact glue0 C (extend (F := []) C hs (by decide +kernel))
private theorem glue2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [7,5] 3) : False := by
  exact glue1 C (extend (F := []) C hs (by decide +kernel))
private theorem glue3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [79,157,313] [7,5] 3) : False := by
  by_cases h : 3 ∈ P
  · exact glue2 C (incl hs h (by decide))
  · exact c2 C (excl hs h)
theorem kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (no7 : 7 ∉ P) : False := by
  apply glue3 C
  obtain ⟨a,b,c⟩ := initial C
  refine ⟨?_,by decide,?_,?_⟩
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> assumption
  · intro p hp hlt
    have := (C.hP p hp).1.two_le
    have := (C.hP p hp).2
    omega
#print axioms kill
end UnitaryFourthFree.Frontier.need_seven
