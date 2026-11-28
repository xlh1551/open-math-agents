import UnitaryFourthChecker
namespace UnitaryFourth
private def threeTree : T := (.W 5 [] (.W 9 [] (.W 17 [3] (.B 19 (.B 31 (.W 33 [] .L) (.W 33 [] .L)) (.B 31 (.W 33 [] .L) (.W 33 [] .L))))))
theorem three_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (h3 : 3 ∉ P)
    (h : ∀ x ∈ ([7, 13, 79, 157, 313] : List ℕ), x ∈ P) : False := by
  refine sound C threeTree [7, 13, 79, 157, 313] [3, 5] 3 (by decide +kernel) ⟨h, by decide, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> assumption
  · intro p hp hlt
    have := (C.hP p hp).1.two_le
    have := (C.hP p hp).2
    omega
private def wallTree : T := (.W 5 [] (.W 9 [] (.W 17 [3] (.B 31 .U (.W 33 [] (.W 65 [3] (.B 73 .U (.B 127 .U (.W 129 [] (.W 257 [3, 7] (.W 513 [3, 5, 7] (.W 1025 [3, 13] (.W 2049 [3, 7, 23] (.W 4097 [3, 11] (.B 8191 .U (.W 8193 [3, 5] (.W 16385 [3, 7] (.W 32769 [3, 7, 19] (.B 55807 .U (.W 65537 [3] (.B 131071 .U (.W 131073 [3, 5] (.W 262145 [3, 19] (.B 516223 (.B 524287 .U (.W 524289 [] (.W 1048577 [3, 5] (.W 2097153 [3, 7] (.W 4194305 [3, 7] .L))))) (.B 524287 (.W 524289 [3, 47] (.B 1048573 (.W 1048577 [3, 7] (.W 2097153 [3, 5, 7] (.W 4194305 [3, 11] (.W 8388609 [3, 7, 47, 61] (.W 16777217 [3, 37] .L))))) (.W 1048577 [3, 7] (.W 2097153 [3, 5, 7] (.W 4194305 [3, 5, 11] (.W 8388609 [3, 7, 47, 61] .L)))))) (.W 524289 [3, 47] (.W 1048577 [3, 7] (.W 2097153 [3, 5, 7] (.W 4194305 [3, 11] .L)))))))))))))))))))))))))))))
theorem wall_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) 
    (h : ∀ x ∈ ([3, 7, 11, 13, 19, 37, 79, 109, 157, 313] : List ℕ), x ∈ P) : False := by
  refine sound C wallTree [3, 7, 11, 13, 19, 37, 79, 109, 157, 313] [5] 3 (by decide +kernel) ⟨h, by decide, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl <;> assumption
  · intro p hp hlt
    have := (C.hP p hp).1.two_le
    have := (C.hP p hp).2
    omega

#print axioms three_kill
#print axioms wall_kill
end UnitaryFourth
