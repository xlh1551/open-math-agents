import UnitaryJointChecker
namespace UnitaryJoint
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
private def tree31 : T := (T.W 5 [] (T.W 9 [] (T.W 17 [3] (T.W 33 [] (T.B 37 (T.W 65 [3] (T.B 73 (T.B 127 (T.W 129 [] (T.B 157 (T.W 257 [3, 5, 11] (T.B 313 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L))) (T.W 257 [3, 5, 11] (T.W 513 [3, 7] T.L)))) (T.W 129 [] (T.B 157 (T.W 257 [3, 5] T.L) (T.W 257 [3, 5] T.L)))) (T.B 127 (T.W 129 [] (T.B 157 (T.W 257 [3, 11] T.L) (T.W 257 [3, 11] T.L))) (T.W 129 [] (T.B 157 (T.W 257 [3] T.L) (T.W 257 [3] T.L)))))) (T.W 65 [3] (T.B 127 (T.W 129 [3] (T.B 151 (T.B 157 (T.W 257 [3, 11] T.L) (T.W 257 [3, 11] T.L)) (T.B 157 (T.W 257 [3, 11] T.L) (T.W 257 [3, 11] T.L)))) (T.W 129 [3] T.L))))))))
theorem force31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h5 : 5 ∉ P) (h : ∀ p ∈ ([3,7,13,19,79] : List ℕ), p ∈ P) : 31 ∈ P := by
  by_contra hx
  refine sound C tree31 [3,7,13,19,79] [5,31] 3 (by decide +kernel) ⟨h, by decide, ?_, ?_⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  · intro p hp hlt
    have hpp := (C.hP p hp).1.two_le
    have hp2 := (C.hP p hp).2
    omega
#print axioms force31
private def tree37 : T := (T.W 5 [] (T.W 9 [] (T.W 17 [3] (T.B 31 (T.W 33 [] (T.B 61 (T.W 65 [3] (T.B 127 (T.W 129 [3, 11] (T.B 151 (T.B 157 (T.W 257 [3, 11] (T.B 313 (T.B 487 (T.W 513 [3, 7] (T.W 1025 [3, 5, 7] T.L)) (T.W 513 [3, 7] (T.W 1025 [3, 5] T.L))) (T.B 487 (T.W 513 [3, 7] (T.W 1025 [3, 5, 7] T.L)) (T.W 513 [3, 7] (T.W 1025 [3, 5] T.L))))) (T.W 257 [3, 11] (T.B 487 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L)))) (T.B 157 (T.W 257 [3, 11] (T.B 313 (T.B 487 (T.W 513 [3, 7] (T.B 607 (T.W 1025 [3, 5, 7] T.L) (T.W 1025 [3, 5, 7] T.L))) (T.W 513 [3, 7] T.L)) (T.B 487 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L)))) (T.W 257 [3, 11] (T.B 487 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L)))))) (T.W 129 [3, 11] (T.B 151 (T.B 157 (T.W 257 [3] (T.B 313 (T.B 487 (T.W 513 [7] T.L) (T.W 513 [7] T.L)) (T.B 487 (T.W 513 [7] T.L) (T.W 513 [7] T.L)))) (T.W 257 [3] (T.B 487 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L)))) (T.B 157 (T.W 257 [3] (T.B 313 (T.B 487 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L)) (T.B 487 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L)))) (T.W 257 [3] (T.B 487 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L)))))))) (T.W 65 [3] (T.B 127 (T.W 129 [3] (T.B 151 (T.B 157 (T.W 257 [3, 11, 13] (T.B 313 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L))) (T.W 257 [3, 11, 13] (T.W 513 [3, 7] T.L))) (T.B 157 (T.W 257 [3, 11, 13] (T.B 313 (T.W 513 [3, 7] T.L) (T.W 513 [3, 7] T.L))) (T.W 257 [3, 11, 13] T.L)))) (T.W 129 [3] (T.B 151 (T.B 157 (T.W 257 [3, 13] T.L) (T.W 257 [3, 13] T.L)) (T.B 157 (T.W 257 [3, 13] T.L) (T.W 257 [3, 13] T.L)))))))) (T.W 33 [] (T.W 65 [3] (T.B 127 (T.W 129 [3] (T.B 151 (T.B 157 (T.W 257 [3, 11] T.L) (T.W 257 [3, 11] T.L)) (T.B 157 (T.W 257 [3, 11] T.L) (T.W 257 [3, 11] T.L)))) (T.W 129 [3] T.L))))))))
theorem force37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (h5 : 5 ∉ P) (h : ∀ p ∈ ([3,7,13,19,79] : List ℕ), p ∈ P) : 37 ∈ P := by
  by_contra hx
  refine sound C tree37 [3,7,13,19,79] [5,37] 3 (by decide +kernel) ⟨h, by decide, ?_, ?_⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  · intro p hp hlt
    have hpp := (C.hP p hp).1.two_le
    have hp2 := (C.hP p hp).2
    omega
#print axioms force37
end UnitaryJoint
