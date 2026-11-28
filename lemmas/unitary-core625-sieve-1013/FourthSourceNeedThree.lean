import UnitaryFourthFreeContext
namespace UnitaryFourthFree.Frontier.need_three
open UnitaryFourthFree
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
theorem c0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [79,157,313] [3,5] 3) : False :=
  sound C (.W 5 [] (.B 7 (.W 9 [] (.B 13 (.W 17 [3] (.B 19 (.B 31 (.W 33 [5] .L) (.W 33 [5] .L)) (.B 31 (.W 33 [5] .L) (.W 33 [5] .L)))) (.W 17 [3] (.B 19 (.B 31 (.W 33 [3] .L) (.W 33 [3] .L)) (.B 31 (.W 33 [3] .L) (.W 33 [3] .L)))))) (.W 9 [] (.W 17 [3] .L)))) _ _ _ (by decide +kernel) hs
theorem kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (no3 : 3 ∉ P) : False := by
  apply c0 C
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
end UnitaryFourthFree.Frontier.need_three
