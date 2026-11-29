import Ternary764Smooth0
import Ternary764Smooth8
import Ternary764Smooth16
import Ternary764Smooth24
import Ternary764Smooth32
import Ternary764Smooth40
import Ternary764Smooth48
import Ternary764Smooth56
import Ternary764Smooth64
import Ternary764Smooth72
import Ternary764Smooth80
import Ternary764Smooth88
import Ternary764Children
namespace Ternary764
theorem all_child_chunks (i : ℕ) (hi : i<96) : childChunk i=true := by
  by_cases z0 : i<8
  · exact chunks_0 i (by omega) z0
  by_cases z8 : i<16
  · exact chunks_8 i (by omega) z8
  by_cases z16 : i<24
  · exact chunks_16 i (by omega) z16
  by_cases z24 : i<32
  · exact chunks_24 i (by omega) z24
  by_cases z32 : i<40
  · exact chunks_32 i (by omega) z32
  by_cases z40 : i<48
  · exact chunks_40 i (by omega) z40
  by_cases z48 : i<56
  · exact chunks_48 i (by omega) z48
  by_cases z56 : i<64
  · exact chunks_56 i (by omega) z56
  by_cases z64 : i<72
  · exact chunks_64 i (by omega) z64
  by_cases z72 : i<80
  · exact chunks_72 i (by omega) z72
  by_cases z80 : i<88
  · exact chunks_80 i (by omega) z80
  exact chunks_88 i (by omega) hi
theorem large_child {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) {q : ℕ}
    (qp : q.Prime) (qc : q∣cofactor) :
    ∃ r ∈ S, r.Prime ∧ 31<r ∧ r∣q+1 ∧ ¬r∣3^764+1 := large_child_of_checks all_child_chunks H qp qc

theorem two_families {B k : ℕ} {S : Finset ℕ} (H : Completion B k S) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, ∃ s ∈ S,
      p≠q ∧ r≠s ∧ 100000000<p ∧ 100000000<q ∧ 31<r ∧ 31<s ∧
      p∣cofactor ∧ q∣cofactor ∧ r∣p+1 ∧ s∣q+1 ∧ ¬r∣3^764+1 ∧ ¬s∣3^764+1 :=
  two_families_of_checks all_child_chunks H
end Ternary764
