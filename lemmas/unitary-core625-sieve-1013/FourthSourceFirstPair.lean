import UnitaryFourthFreeContext
namespace UnitaryFourthFree.Frontier.first_pair
open UnitaryFourthFree
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
theorem c0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [73,61,37,31,23,19,7,3,79,157,313] [11,13,5] 65) : False :=
  sound C (.B 127 (.W 129 [3,7,11] (.B 139 (.W 257 [3,5,11] (.B 277 (.B 367 (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L))) (.B 367 (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L))))) (.B 223 (.B 229 (.W 257 [3,5,11] (.B 457 (.B 487 (.W 513 [3,5,7] .L) (.W 513 [3,5,7] .L)) (.B 487 (.W 513 [3,5,7] .L) (.W 513 [3,5,7] .L)))) (.W 257 [3,5,11] (.B 367 (.B 487 (.W 513 [3,5,7,11] .L) (.W 513 [3,5,7,11] .L)) (.B 487 (.W 513 [3,5,7,11] .L) (.W 513 [3,5,7,11] .L))))) (.B 229 (.W 257 [3,5,11] (.B 457 (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)) (.B 487 (.W 513 [3,7] .L) (.W 513 [3,7] .L)))) (.W 257 [3,5,11] (.B 367 (.B 487 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L)) (.B 487 (.W 513 [3,7,11] .L) (.W 513 [3,7,11] .L)))))))) (.W 129 [3,7,11] (.B 139 (.W 257 [3,5] .L) (.B 223 (.B 229 (.W 257 [3,5] .L) (.W 257 [3,5] .L)) (.B 229 (.W 257 [3,5] .L) (.W 257 [3,5] .L)))))) _ _ _ (by decide +kernel) hs
theorem c1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [61,37,31,23,19,7,3,79,157,313] [73,11,13,5] 65) : False :=
  sound C (.B 127 (.W 129 [3,7,11] (.B 139 (.W 257 [3,11] .L) (.B 223 (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] .L))))) (.W 129 [3,7,11] (.B 139 (.W 257 [3] .L) (.B 223 (.B 229 (.W 257 [3] .L) (.W 257 [3] .L)) (.B 229 (.W 257 [3] .L) (.W 257 [3] .L)))))) _ _ _ (by decide +kernel) hs
theorem c2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37,31,23,19,7,3,79,157,313] [61,11,13,5] 33) : False :=
  sound C (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3,7] (.B 139 (.W 257 [3,5,11,13] .L) (.B 223 (.B 229 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 229 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))))) (.W 129 [3,7] (.B 139 (.W 257 [3,5,13] .L) (.B 223 (.B 229 (.W 257 [3,5,13] .L) (.W 257 [3,5,13] .L)) (.B 229 (.W 257 [3,5,13] .L) (.W 257 [3,5,13] .L)))))) (.B 127 (.W 129 [3,7] (.B 139 (.W 257 [3,11,13] .L) (.B 223 (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L)) (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L))))) (.W 129 [3,7] (.B 139 (.W 257 [3,13] .L) (.B 223 (.B 229 (.W 257 [3,13] .L) (.W 257 [3,13] .L)) (.B 229 (.W 257 [3,13] .L) (.W 257 [3,13] .L)))))))) _ _ _ (by decide +kernel) hs
theorem c3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,23,19,7,3,79,157,313] [37,11,13,5] 33) : False :=
  sound C (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,7,11] (.B 139 (.B 151 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 151 (.B 223 (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.B 223 (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 229 (.W 257 [3,11] .L) (.W 257 [3,11] .L)))))) (.W 129 [3,7,11] (.B 139 .L (.B 151 (.B 223 (.B 229 (.W 257 [3] .L) (.W 257 [3] .L)) (.B 229 .L (.W 257 [3] .L))) (.B 223 (.B 229 .L (.W 257 [3] .L)) (.B 229 .L (.W 257 [3] .L)))))))) (.W 65 [3,5] (.B 127 (.W 129 [3,7] (.B 139 (.B 151 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L)) (.B 151 (.B 223 (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L)) (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L))) (.B 223 (.B 229 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L)) (.B 229 .L (.W 257 [3,11,13] .L)))))) (.W 129 [3,7] .L)))) _ _ _ (by decide +kernel) hs
theorem c4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [23,19,7,3,79,157,313] [31,11,13,5] 17) : False :=
  sound C (.W 33 [3] (.B 37 (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3,7] (.B 139 .L (.B 223 (.B 229 .L (.W 257 [3,5,11] .L)) (.B 229 .L (.W 257 [3,5,11] .L))))) (.W 129 [3,7] .L)) (.B 127 (.W 129 [3,7] .L) (.W 129 [3,7] .L)))) (.W 65 [3,5] (.B 127 (.W 129 [3,7] .L) (.W 129 [3,7] .L))))) _ _ _ (by decide +kernel) hs
theorem c5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [29,19,7,3,79,157,313] [23,11,13,5] 17) : False :=
  sound C (.B 31 (.W 33 [3] (.B 37 (.B 61 (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3,5,11] (.B 223 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,5,11] (.B 223 (.W 257 [3,5] .L) (.W 257 [3,5] .L)))) (.B 127 (.W 129 [3,5,11] (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.W 129 [3,5,11] (.B 223 (.W 257 [3] .L) (.W 257 [3] .L)))))) (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3,5] (.B 223 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.W 129 [3,5] (.B 223 (.W 257 [3,5,13] .L) (.W 257 [3,5,13] .L)))) (.B 127 (.W 129 [3,5] (.B 223 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L))) (.W 129 [3,5] .L))))) (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,5,11] (.B 151 (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L)))) (.W 129 [3,5,11] .L))) (.W 65 [3,5] (.B 127 (.W 129 [3,5] .L) (.W 129 [3,5] .L)))))) (.W 33 [3] (.B 37 (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3,5] .L) (.W 129 [3,5] .L)) (.B 127 (.W 129 [3,5] .L) (.W 129 [3,5] .L)))) (.W 65 [3,5] .L)))) _ _ _ (by decide +kernel) hs
theorem c6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [41,37,31,19,7,3,79,157,313] [29,23,11,13,5] 33) : False :=
  sound C (.B 61 (.W 65 [3] (.B 73 (.B 127 (.W 129 [3,11] (.B 163 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,11] (.B 163 (.W 257 [3,5] .L) (.W 257 [3,5] .L)))) (.B 127 (.W 129 [3,11] (.B 163 (.W 257 [3,11] .L) (.W 257 [3,11] .L))) (.W 129 [3,11] .L)))) (.W 65 [3] (.B 73 (.B 127 (.W 129 [3] (.B 163 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.W 129 [3] .L)) (.B 127 (.W 129 [3] (.B 163 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L))) (.W 129 [3] .L))))) _ _ _ (by decide +kernel) hs
theorem c7 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [47,37,31,19,7,3,79,157,313] [41,29,23,11,13,5] 33) : False :=
  sound C (.B 61 (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3,11] (.B 139 (.W 257 [3,5,11] .L) (.B 223 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)))) (.W 129 [3,11] (.B 139 (.W 257 [3,5,11] .L) (.B 223 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))))) (.B 127 (.W 129 [3,11] (.B 139 (.W 257 [3,11] .L) (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L)))) (.W 129 [3,11] (.B 139 .L (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L))))))) (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3] (.B 139 (.W 257 [3,5,11,13] .L) (.B 223 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)))) (.W 129 [3] (.B 139 .L (.B 223 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))))) (.B 127 (.W 129 [3] (.B 139 (.W 257 [3,11,13] .L) (.B 223 (.W 257 [3,11,13] .L) (.W 257 [3,11,13] .L)))) (.W 129 [3] .L))))) _ _ _ (by decide +kernel) hs
theorem c8 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [59,37,31,19,7,3,79,157,313] [47,41,29,23,11,13,5] 33) : False :=
  sound C (.B 61 (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3,11] (.B 223 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,11] (.B 223 (.W 257 [3,5] .L) (.W 257 [3,5] .L)))) (.B 127 (.W 129 [3,11] (.B 223 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))) (.W 129 [3,11] .L)))) (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3] (.B 223 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L))) (.W 129 [3] .L)) (.B 127 (.W 129 [3] .L) (.W 129 [3] .L))))) _ _ _ (by decide +kernel) hs
theorem c9 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [61,37,31,19,7,3,79,157,313] [59,47,41,29,23,11,13,5] 33) : False :=
  sound C (.W 65 [3,5] (.B 73 (.B 83 (.B 127 (.W 129 [11] (.W 257 [3,5,11] .L)) (.W 129 [11] .L)) (.B 127 (.W 129 [3,5,7,11] (.B 139 (.B 191 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 167 (.W 257 [3,5,11] .L) (.B 191 (.B 223 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 223 (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L)) (.B 239 (.W 257 [3,5,11] .L) (.W 257 [3,5,11] .L))))))) (.W 129 [3,5,7,11] (.B 139 .L (.B 167 .L (.B 191 (.B 223 (.W 257 [3,5] .L) (.W 257 [3,5] .L)) (.B 223 (.B 239 .L (.W 257 [3,5] .L)) (.B 239 .L (.W 257 [3,5,11] .L))))))))) (.B 83 (.B 127 (.W 129 [11] (.W 257 [3,11] .L)) (.W 129 [11] .L)) (.B 127 (.W 129 [3,5,7,11] (.B 139 (.B 191 (.W 257 [3,11] .L) (.W 257 [3,11,13] .L)) (.B 167 (.W 257 [3,11] .L) (.B 191 (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 223 (.B 239 (.W 257 [3,11] .L) (.W 257 [3,11,13] .L)) (.B 239 .L (.W 257 [3,11,13] .L))))))) (.W 129 [3,5,7,11] .L))))) _ _ _ (by decide +kernel) hs
theorem c10 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37,31,19,7,3,79,157,313] [61,59,47,41,29,23,11,13,5] 33) : False :=
  sound C (.W 65 [3,5] (.B 73 (.B 83 (.B 127 (.W 129 [3] (.W 257 [3,5,11,13] .L)) (.W 129 [3] .L)) (.B 127 (.W 129 [3,5,7] (.B 139 .L (.B 167 .L (.B 191 (.B 223 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 223 (.B 239 (.W 257 [3,5,11,13] .L) (.W 257 [3,5,11,13] .L)) (.B 239 .L (.W 257 [3,5,11,13] .L))))))) (.W 129 [3,5,7] .L))) (.B 83 (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)) (.B 127 (.W 129 [3,5,7] .L) (.W 129 [3,5,7] .L))))) _ _ _ (by decide +kernel) hs
theorem c11 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,19,7,3,79,157,313] [37,29,23,11,13,5] 33) : False :=
  sound C (.B 41 (.B 61 (.W 65 [3] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3] (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.B 47 (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,11] (.B 139 .L (.B 151 (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L)) (.B 223 (.W 257 [3,11] .L) (.W 257 [3,11] .L))))) (.W 129 [3,11] .L))) (.W 65 [3,5] (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.B 59 (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,5] (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.B 61 (.W 65 [3,5] (.B 83 (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L)) (.B 113 (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L)) (.B 127 (.W 129 [3,5,7,11] .L) (.W 129 [3,5,7,11] .L))))) (.W 65 [3,5] (.B 83 (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)) (.B 113 (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)) (.B 127 (.W 129 [3,5,7] .L) (.W 129 [3,5,7] .L))))))))) _ _ _ (by decide +kernel) hs
theorem c12 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19,7,3,79,157,313] [31,29,23,11,13,5] 17) : False :=
  sound C (.W 33 [3] (.B 37 (.B 41 (.W 65 [3] (.B 73 (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)) (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.B 47 (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)) (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.B 59 (.W 65 [3,5] (.B 73 (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)) (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.W 65 [3,5] (.B 73 (.B 83 (.B 127 (.W 129 [] .L) (.W 129 [] .L)) (.B 127 (.W 129 [3,5,7] .L) (.W 129 [3,5,7] .L))) (.B 83 .L (.B 127 (.W 129 [3,5,7] .L) (.W 129 [3,5,7] .L)))))))) (.B 41 (.W 65 [3] .L) (.B 47 (.W 65 [3,5] (.B 127 (.W 129 [3] .L) (.W 129 [3] .L))) (.B 59 (.W 65 [3,5] .L) (.W 65 [3,5] .L)))))) _ _ _ (by decide +kernel) hs
theorem c13 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [19,11,13,5] 17) : False :=
  sound C (.B 23 (.B 31 (.W 33 [3] (.B 61 (.W 65 [3,5,7] (.B 127 (.W 129 [3,7,11] .L) (.W 129 [3,7,11] .L))) (.W 65 [3,5,7] (.B 127 (.W 129 [3,7] .L) (.W 129 [3,7] .L))))) (.W 33 [3] (.W 65 [3,5,7] .L))) (.B 29 (.B 31 (.W 33 [3] (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,5,11] .L) (.W 129 [3,5,11] .L))) (.W 65 [3,5] (.B 127 (.W 129 [3,5] .L) (.W 129 [3,5] .L))))) (.W 33 [3] (.W 65 [3,5] .L))) (.B 31 (.W 33 [3] (.B 41 (.B 61 (.W 65 [3,7] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,7] .L)) (.B 47 (.B 61 (.W 65 [3,5,7] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,5,7] (.B 127 (.W 129 [3] .L) (.W 129 [3] .L)))) (.B 59 (.B 61 (.W 65 [3,5] (.B 127 (.W 129 [3,11] .L) (.W 129 [3,11] .L))) (.W 65 [3,5] .L)) (.B 61 (.W 65 [3,5,7] (.B 83 .L (.B 127 (.W 129 [3,5,7,11] .L) (.W 129 [3,5,7,11] .L)))) (.W 65 [3,5,7] .L)))))) (.W 33 [3] (.B 41 (.W 65 [3,7] .L) (.B 47 (.W 65 [3,5,7] .L) (.B 59 (.W 65 [3,5] .L) (.W 65 [3,5,7] .L)))))))) _ _ _ (by decide +kernel) hs
theorem c14 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [7,11,13,5] 5) : False :=
  sound C (.W 9 [] (.W 17 [3] (.B 19 (.B 23 (.B 31 (.W 33 [] (.B 37 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)))) (.W 33 [] (.B 37 (.W 65 [3] .L) (.W 65 [3] .L)))) (.B 29 (.B 31 (.W 33 [] (.B 37 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)))) (.W 33 [] .L)) (.B 31 (.W 33 [] (.B 37 (.B 47 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 59 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)))) (.B 47 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 59 (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)) (.B 61 (.W 65 [3] .L) (.W 65 [3] .L)))))) (.W 33 [] .L)))) (.B 23 (.B 31 (.W 33 [] (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L))) (.W 33 [] .L)) (.B 29 (.B 31 (.W 33 [] .L) (.W 33 [] .L)) (.B 31 (.W 33 [] (.B 47 (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L)) (.B 59 .L (.B 61 (.W 65 [3,7] .L) (.W 65 [3,7] .L))))) (.W 33 [] .L))))))) _ _ _ (by decide +kernel) hs
theorem c15 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [79,157,313] [3,11,13,5] 3) : False :=
  sound C (.W 5 [] (.B 7 (.W 9 [] (.W 17 [3] (.B 19 (.B 31 (.W 33 [3] .L) (.W 33 [3] .L)) (.B 31 (.W 33 [3] .L) (.W 33 [3] .L))))) (.W 9 [] (.W 17 [3] .L)))) _ _ _ (by decide +kernel) hs
private theorem glue0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [61,37,31,23,19,7,3,79,157,313] [11,13,5] 65) : False := by
  by_cases h : 73 ∈ P
  · exact c0 C (incl hs h (by decide))
  · exact c1 C (excl hs h)
private theorem glue1 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [61,37,31,23,19,7,3,79,157,313] [11,13,5] 33) : False := by
  exact glue0 C (extend (F := [3,5]) C hs (by decide +kernel))
private theorem glue2 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37,31,23,19,7,3,79,157,313] [11,13,5] 33) : False := by
  by_cases h : 61 ∈ P
  · exact glue1 C (incl hs h (by decide))
  · exact c2 C (excl hs h)
private theorem glue3 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,23,19,7,3,79,157,313] [11,13,5] 33) : False := by
  by_cases h : 37 ∈ P
  · exact glue2 C (incl hs h (by decide))
  · exact c3 C (excl hs h)
private theorem glue4 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,23,19,7,3,79,157,313] [11,13,5] 17) : False := by
  exact glue3 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue5 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [23,19,7,3,79,157,313] [11,13,5] 17) : False := by
  by_cases h : 31 ∈ P
  · exact glue4 C (incl hs h (by decide))
  · exact c4 C (excl hs h)
private theorem glue6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37,31,19,7,3,79,157,313] [59,47,41,29,23,11,13,5] 33) : False := by
  by_cases h : 61 ∈ P
  · exact c9 C (incl hs h (by decide))
  · exact c10 C (excl hs h)
private theorem glue7 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37,31,19,7,3,79,157,313] [47,41,29,23,11,13,5] 33) : False := by
  by_cases h : 59 ∈ P
  · exact c8 C (incl hs h (by decide))
  · exact glue6 C (excl hs h)
private theorem glue8 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37,31,19,7,3,79,157,313] [41,29,23,11,13,5] 33) : False := by
  by_cases h : 47 ∈ P
  · exact c7 C (incl hs h (by decide))
  · exact glue7 C (excl hs h)
private theorem glue9 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [37,31,19,7,3,79,157,313] [29,23,11,13,5] 33) : False := by
  by_cases h : 41 ∈ P
  · exact c6 C (incl hs h (by decide))
  · exact glue8 C (excl hs h)
private theorem glue10 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,19,7,3,79,157,313] [29,23,11,13,5] 33) : False := by
  by_cases h : 37 ∈ P
  · exact glue9 C (incl hs h (by decide))
  · exact c11 C (excl hs h)
private theorem glue11 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [31,19,7,3,79,157,313] [29,23,11,13,5] 17) : False := by
  exact glue10 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue12 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19,7,3,79,157,313] [29,23,11,13,5] 17) : False := by
  by_cases h : 31 ∈ P
  · exact glue11 C (incl hs h (by decide))
  · exact c12 C (excl hs h)
private theorem glue13 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19,7,3,79,157,313] [23,11,13,5] 17) : False := by
  by_cases h : 29 ∈ P
  · exact c5 C (incl hs h (by decide))
  · exact glue12 C (excl hs h)
private theorem glue14 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [19,7,3,79,157,313] [11,13,5] 17) : False := by
  by_cases h : 23 ∈ P
  · exact glue5 C (incl hs h (by decide))
  · exact glue13 C (excl hs h)
private theorem glue15 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [11,13,5] 17) : False := by
  by_cases h : 19 ∈ P
  · exact glue14 C (incl hs h (by decide))
  · exact c13 C (excl hs h)
private theorem glue16 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [11,13,5] 9) : False := by
  exact glue15 C (extend (F := [3]) C hs (by decide +kernel))
private theorem glue17 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [7,3,79,157,313] [11,13,5] 5) : False := by
  exact glue16 C (extend (F := []) C hs (by decide +kernel))
private theorem glue18 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [11,13,5] 5) : False := by
  by_cases h : 7 ∈ P
  · exact glue17 C (incl hs h (by decide))
  · exact c14 C (excl hs h)
private theorem glue19 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [3,79,157,313] [11,13,5] 3) : False := by
  exact glue18 C (extend (F := []) C hs (by decide +kernel))
private theorem glue20 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) (hs : St P [79,157,313] [11,13,5] 3) : False := by
  by_cases h : 3 ∈ P
  · exact glue19 C (incl hs h (by decide))
  · exact c15 C (excl hs h)
theorem kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) (no11 : 11 ∉ P) (no13 : 13 ∉ P) : False := by
  apply glue20 C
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
end UnitaryFourthFree.Frontier.first_pair
