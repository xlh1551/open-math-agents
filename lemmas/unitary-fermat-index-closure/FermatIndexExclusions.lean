import FermatIndexBlock0
import FermatIndexBlock6
import FermatIndexBlock12
import FermatIndexBlock18
import FermatIndexBlock24
import FermatIndexBlock30
import FermatIndexBlock36
import FermatIndexBlock42
import FermatIndexBlock48
import FermatIndexBlock54
import FermatIndexBlock60
import FermatIndexBlock66
import FermatIndexBlock72
import FermatIndexBlock78
import FermatIndexBlock84
import FermatIndexBlock90
import FermatFirstTwenty
namespace FermatIndexClosure
def excludedIndices : List ℕ := [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32,36,38,39,42,43,52,55,58,61,62,65,71,73,75,77,81,83,86,88,90,93,99,103,107,116,117,122,125,133,142,144,147,164,166,178,184,195,201,205,215,226,228,232,250,251,256,259,274,284,286,287,298,299,316,334,338,343,353,375,376,398,416,417,425,431,459]

theorem forbidden_indices {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : 4∣padicValNat 2 n) :
    (padicValNat 2 n).factorization 2 ∉ excludedIndices := by
  intro mem
  have C := candidate h hs four
  simp only [excludedIndices,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
  · exact exclude2 (eq ▸ C)
  · exact exclude3 (eq ▸ C)
  · exact exclude4 (eq ▸ C)
  · exact exclude5 (eq ▸ C)
  · exact exclude6 (eq ▸ C)
  · exact exclude7 (eq ▸ C)
  · exact exclude8 (eq ▸ C)
  · exact exclude9 (eq ▸ C)
  · exact exclude10 (eq ▸ C)
  · exact exclude11 (eq ▸ C)
  · exact exclude12 (eq ▸ C)
  · exact exclude13 (eq ▸ C)
  · exact exclude14 (eq ▸ C)
  · exact exclude15 (eq ▸ C)
  · exact exclude16 (eq ▸ C)
  · exact exclude17 (eq ▸ C)
  · exact exclude18 (eq ▸ C)
  · exact exclude19 (eq ▸ C)
  · exact exclude21 (eq ▸ C)
  · exact exclude22 (eq ▸ C)
  · exact exclude23 (eq ▸ C)
  · exact exclude25 (eq ▸ C)
  · exact exclude26 (eq ▸ C)
  · exact exclude27 (eq ▸ C)
  · exact exclude28 (eq ▸ C)
  · exact exclude29 (eq ▸ C)
  · exact exclude30 (eq ▸ C)
  · exact exclude31 (eq ▸ C)
  · exact exclude32 (eq ▸ C)
  · exact exclude36 (eq ▸ C)
  · exact exclude38 (eq ▸ C)
  · exact exclude39 (eq ▸ C)
  · exact exclude42 (eq ▸ C)
  · exact exclude43 (eq ▸ C)
  · exact exclude52 (eq ▸ C)
  · exact exclude55 (eq ▸ C)
  · exact exclude58 (eq ▸ C)
  · exact exclude61 (eq ▸ C)
  · exact exclude62 (eq ▸ C)
  · exact exclude65 (eq ▸ C)
  · exact exclude71 (eq ▸ C)
  · exact exclude73 (eq ▸ C)
  · exact exclude75 (eq ▸ C)
  · exact exclude77 (eq ▸ C)
  · exact exclude81 (eq ▸ C)
  · exact exclude83 (eq ▸ C)
  · exact exclude86 (eq ▸ C)
  · exact exclude88 (eq ▸ C)
  · exact exclude90 (eq ▸ C)
  · exact exclude93 (eq ▸ C)
  · exact exclude99 (eq ▸ C)
  · exact exclude103 (eq ▸ C)
  · exact exclude107 (eq ▸ C)
  · exact exclude116 (eq ▸ C)
  · exact exclude117 (eq ▸ C)
  · exact exclude122 (eq ▸ C)
  · exact exclude125 (eq ▸ C)
  · exact exclude133 (eq ▸ C)
  · exact exclude142 (eq ▸ C)
  · exact exclude144 (eq ▸ C)
  · exact exclude147 (eq ▸ C)
  · exact exclude164 (eq ▸ C)
  · exact exclude166 (eq ▸ C)
  · exact exclude178 (eq ▸ C)
  · exact exclude184 (eq ▸ C)
  · exact exclude195 (eq ▸ C)
  · exact exclude201 (eq ▸ C)
  · exact exclude205 (eq ▸ C)
  · exact exclude215 (eq ▸ C)
  · exact exclude226 (eq ▸ C)
  · exact exclude228 (eq ▸ C)
  · exact exclude232 (eq ▸ C)
  · exact exclude250 (eq ▸ C)
  · exact exclude251 (eq ▸ C)
  · exact exclude256 (eq ▸ C)
  · exact exclude259 (eq ▸ C)
  · exact exclude274 (eq ▸ C)
  · exact exclude284 (eq ▸ C)
  · exact exclude286 (eq ▸ C)
  · exact exclude287 (eq ▸ C)
  · exact exclude298 (eq ▸ C)
  · exact exclude299 (eq ▸ C)
  · exact exclude316 (eq ▸ C)
  · exact exclude334 (eq ▸ C)
  · exact exclude338 (eq ▸ C)
  · exact exclude343 (eq ▸ C)
  · exact exclude353 (eq ▸ C)
  · exact exclude375 (eq ▸ C)
  · exact exclude376 (eq ▸ C)
  · exact exclude398 (eq ▸ C)
  · exact exclude416 (eq ▸ C)
  · exact exclude417 (eq ▸ C)
  · exact exclude425 (eq ▸ C)
  · exact exclude431 (eq ▸ C)
  · exact exclude459 (eq ▸ C)

#print axioms forbidden_indices
end FermatIndexClosure
