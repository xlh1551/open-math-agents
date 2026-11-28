import UnitaryFourthFreeContext
namespace UnitaryFourthFree.Frontier.second_pair
open UnitaryFourthFree
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
theorem c0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [23,13,7,3,79,157,313] [11,19,5] 17) : False :=
  sound C (.B 31 (.W 33 [5] (.B 61 (.W 65 [3,7] (.B 103 (.B 127 (.W 129 [3,7,11] (.B 199 (.W 257 [3,5,11] .L) (.B 229 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))) (.W 129 [3,7,11] (.B 199 (.W 257 [3,5] .L) (.B 229 (.W 257 [3,5] .L) (.W 257 [3,5] .L))))) (.B 127 (.W 129 [3,7,11] (.B 199 (.W 257 [3,11] .L) (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] .L)))) (.W 129 [3,7,11] (.B 199 (.W 257 [3] .L) (.B 229 (.W 257 [3] .L) (.W 257 [3] .L))))))) (.W 65 [3,7] (.B 103 (.B 127 (.W 129 [3,7] (.B 199 (.W 257 [3,5,11,13] .L) (.B 229 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))) (.W 129 [3,7] (.B 199 (.W 257 [3,5,13] .L) (.B 229 (.W 257 [3,5,13] .L) (.W 257 [3,5,13] .L))))) (.B 127 (.W 129 [3,7] (.B 199 (.W 257 [3,11,13] .L) (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L)))) (.W 129 [3,7] (.B 199 .L (.B 229 .L (.W 257 [3,13] .L))))))))) (.W 33 [5] (.W 65 [3,7] (.B 103 (.B 127 (.W 129 [3,7] .L) (.W 129 [3,7] .L)) (.B 127 (.W 129 [3,7] .L) (.W 129 [3,7] .L)))))) _ _ _ (by decide +kernel) hs
theorem c1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [29,13,7,3,79,157,313] [23,11,19,5] 17) : False :=
  sound C (.B 31 (.W 33 [5] (.B 61 (.W 65 [3] (.B 103 (.B 127 (.W 129 [5,11] (.W 257 [3,5,11] .L)) (.W 129 [5,11] (.W 257 [3,5] .L))) (.B 127 (.W 129 [5,11] (.W 257 [3,11] .L)) (.W 129 [5,11] (.W 257 [3] .L))))) (.W 65 [3] (.B 103 (.B 127 (.W 129 [3,5] (.W 257 [3,5,11,13] .L)) (.W 129 [3,5] .L)) (.B 127 (.W 129 [3,5] (.W 257 [3,11,13] .L)) (.W 129 [3,5] .L)))))) (.W 33 [5] (.W 65 [3] (.B 103 (.B 127 (.W 129 [5] .L) (.W 129 [5] .L)) (.B 127 (.W 129 [5] .L) (.W 129 [5] .L)))))) _ _ _ (by decide +kernel) hs
theorem c2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [47,31,13,7,3,79,157,313] [29,23,11,19,5] 33) : False :=
  sound C (.B 61 (.W 65 [3,7] (.B 103 (.B 127 (.W 129 [3,11] (.B 199 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,11] (.B 199 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))) (.B 127 (.W 129 [3,11] (.B 199 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.W 129 [3,11] (.B 199 .L (.W 257 [3,11] .L)))))) (.W 65 [3,7] (.B 103 (.B 127 (.W 129 [3] (.B 199 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.W 129 [3] .L)) (.B 127 (.W 129 [3] (.B 199 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L))) (.W 129 [3] .L))))) _ _ _ (by decide +kernel) hs
theorem c3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,13,7,3,79,157,313] [47,29,23,11,19,5] 33) : False :=
  sound C (.B 59 (.B 61 (.W 65 [3] (.B 103 (.B 127 (.W 129 [3,11] (.W 257 [3,5,11] .L)) (.W 129 [3,11] .L)) (.B 127 (.W 129 [3,11] (.W 257 [3,5,11] .L)) (.W 129 [3,11] .L)))) (.W 65 [3] (.B 103 (.B 127 (.W 129 [3] (.W 257 [3,5,11,13] .L)) (.W 129 [3] .L)) (.B 127 (.W 129 [3] .L) (.W 129 [3] .L))))) (.B 61 (.W 65 [3,7] (.B 103 (.B 127 (.W 129 [3,5,7,11] (.B 149 .L (.B 191 (.B 199 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 199 (.W 257 [3,5,11] .L) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))))) (.W 129 [3,5,7,11] .L)) (.B 127 (.W 129 [3,5,7,11] (.B 149 .L (.B 191 (.B 199 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 199 .L (.B 239 .L (.W 257 [3,5,11] .L)))))) (.W 129 [3,5,7,11] .L)))) (.W 65 [3,7] (.B 103 (.B 127 (.W 129 [3,5,7] .L) (.W 129 [3,5,7] .L)) (.B 127 (.W 129 [3,5,7] .L) (.W 129 [3,5,7] .L)))))) _ _ _ (by decide +kernel) hs
theorem c4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [13,7,3,79,157,313] [31,29,23,11,19,5] 17) : False :=
  sound C (.W 33 [5] (.B 47 (.W 65 [3,7] (.B 103 (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)) (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.B 59 (.W 65 [3] .L) (.W 65 [3,7] (.B 103 (.B 127 (.W 129 [3,5,7] .L) (.W 129 [3,5,7] .L)) (.B 127 (.W 129 [3,5,7] .L) (.W 129 [3,5,7] .L))))))) _ _ _ (by decide +kernel) hs
theorem c5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [13,11,19,5] 9) : False :=
  sound C (.W 17 [3] (.B 23 (.B 31 (.W 33 [3] (.B 61 (.W 65 [3,5,7] (.B 127 (.W 129 [3,7,11] .L) (.W 129 [3,7,11] .L))) (.W 65 [3,5,7] (.B 127 (.W 129 [3,7] .L) (.W 129 [3,7] .L))))) (.W 33 [3] (.W 65 [3,5,7] .L))) (.B 29 (.B 31 (.W 33 [3] (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,5,11] .L) (.W 129 [3,5,11] .L))) (.W 65 [3,5] (.B 127 (.W 129 [3,5] .L) (.W 129 [3,5] .L))))) (.W 33 [3] (.W 65 [3,5] .L))) (.B 31 (.W 33 [3] (.B 41 (.B 61 (.W 65 [3,7] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,7] .L)) (.B 47 (.B 61 (.W 65 [3,5,7] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,5,7] (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.B 59 (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,5] .L)) (.B 61 (.W 65 [3,5,7] (.B 83 .L (.B 127 (.W 129 [3,5,7,11] .L) (.W 129 [3,5,7,11] .L)))) (.W 65 [3,5,7] .L)))))) (.W 33 [3] (.B 41 (.W 65 [3,7] .L) (.B 47 (.W 65 [3,5,7] .L) (.B 59 (.W 65 [3,5] .L) (.W 65 [3,5,7] .L))))))))) _ _ _ (by decide +kernel) hs
theorem c6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [7,11,19,5] 5) : False :=
  sound C (.W 9 [] (.W 17 [3] (.B 23 (.B 31 (.W 33 [] (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L))) (.W 33 [] .L)) (.B 29 (.B 31 (.W 33 [] .L) (.W 33 [] .L)) (.B 31 (.W 33 [] (.B 47 (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L)) (.B 59 .L (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L))))) (.W 33 [] .L)))))) _ _ _ (by decide +kernel) hs
theorem c7 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [79,157,313] [3,11,19,5] 3) : False :=
  sound C (.W 5 [] (.B 7 (.W 9 [] (.B 13 (.W 17 [3] (.B 31 (.W 33 [5] .L) (.W 33 [5] .L))) (.W 17 [3] (.B 31 (.W 33 [3] .L) (.W 33 [3] .L))))) (.W 9 [] (.W 17 [3] .L)))) _ _ _ (by decide +kernel) hs
private theorem glue0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,13,7,3,79,157,313] [29,23,11,19,5] 33) : False := by
  by_cases h : 47 ∈ P
  · exact c2 C (incl hs h (by decide))
  · exact c3 C (excl hs h)
private theorem glue1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,13,7,3,79,157,313] [29,23,11,19,5] 17) : False := by
  exact glue0 C (extend (F := [5]) C hs (by decide +kernel))
private theorem glue2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [13,7,3,79,157,313] [29,23,11,19,5] 17) : False := by
  by_cases h : 31 ∈ P
  · exact glue1 C (incl hs h (by decide))
  · exact c4 C (excl hs h)
private theorem glue3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [13,7,3,79,157,313] [23,11,19,5] 17) : False := by
  by_cases h : 29 ∈ P
  · exact c1 C (incl hs h (by decide))
  · exact glue2 C (excl hs h)
private theorem glue4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [13,7,3,79,157,313] [11,19,5] 17) : False := by
  by_cases h : 23 ∈ P
  · exact c0 C (incl hs h (by decide))
  · exact glue3 C (excl hs h)
private theorem glue5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [13,7,3,79,157,313] [11,19,5] 9) : False := by
  exact glue4 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [11,19,5] 9) : False := by
  by_cases h : 13 ∈ P
  · exact glue5 C (incl hs h (by decide))
  · exact c5 C (excl hs h)
private theorem glue7 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [11,19,5] 5) : False := by
  exact glue6 C (extend (F := []) C hs (by decide +kernel))
private theorem glue8 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [11,19,5] 5) : False := by
  by_cases h : 7 ∈ P
  · exact glue7 C (incl hs h (by decide))
  · exact c6 C (excl hs h)
private theorem glue9 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [11,19,5] 3) : False := by
  exact glue8 C (extend (F := []) C hs (by decide +kernel))
private theorem glue10 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [79,157,313] [11,19,5] 3) : False := by
  by_cases h : 3 ∈ P
  · exact glue9 C (incl hs h (by decide))
  · exact c7 C (excl hs h)
theorem kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (no11 : 11 ∉ P) (no19 : 19 ∉ P) : False := by
  apply glue10 C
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
end UnitaryFourthFree.Frontier.second_pair
