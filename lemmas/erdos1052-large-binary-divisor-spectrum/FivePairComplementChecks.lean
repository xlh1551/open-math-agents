import FivePairComplementRule
namespace FivePairComplementChecks
open FiveNoFive FiveExceptionalBlocks FivePairComplementRule FermatSquarefree
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
private theorem batchPrime1301 : Nat.Prime 1301 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,2),(5,2),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4339 : Nat.Prime 4339 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=13) (fs:=[(2,1),(3,2),(241,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4397 : Nat.Prime 4397 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(7,1),(157,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime164881 : Nat.Prime 164881 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=18) (fs:=[(2,4),(3,2),(5,1),(229,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime217771 : Nat.Prime 217771 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=18) (fs:=[(2,1),(3,1),(5,1),(7,1),(17,1),(61,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime329761 : Nat.Prime 329761 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=19) (fs:=[(2,5),(3,2),(5,1),(229,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1083451 : Nat.Prime 1083451 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=21) (fs:=[(2,1),(3,1),(5,2),(31,1),(233,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime695641 : Nat.Prime 695641 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=20) (fs:=[(2,3),(3,1),(5,1),(11,1),(17,1),(31,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime4173847 : Nat.Prime 4173847 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=22) (fs:=[(2,1),(3,1),(695641,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime695641
private theorem residue {l e v fuel : ℕ} (le : e<2^fuel) (ev : FermatIndexClosure.power 2 fuel e l=v) : (2:ZMod l)^e=(v:ZMod l) := by
  rw [FermatIndexClosure.power_eq le] at ev
  rw [←Nat.cast_ofNat (R:=ZMod l) (n:=2),←Nat.cast_pow,←ev,ZMod.natCast_mod]
private theorem stop5 : Forbidden 5 := block_residue (by norm_num1) (by decide) (by decide) (by decide)
private theorem stop4339 : Forbidden 4339 := block_step batchPrime4339 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (@stop5)
private theorem stop164881 : Forbidden 164881 := block_step batchPrime164881 (by decide) (by decide) batchPrime4339 (by decide) (by decide) (@stop4339)
private theorem stop329761 : Forbidden 329761 := block_step batchPrime329761 (by decide) (by decide) batchPrime164881 (by decide) (by decide) (@stop164881)
private theorem bad1524397 {n R : ℕ} {S : Finset ℕ} (D : Data n S) (orm : R∈ordinary n S) (eq : block 1524397=27439147*R) : False := by
  have h1 : (2:ZMod 329761)^217771=(61244:ℕ) := residue (fuel:=18) (by decide) (by decide +kernel)
  have h2 : (2:ZMod 329761)^1524397=(151679:ℕ) := residue (fuel:=21) (by decide) (by decide +kernel)
  apply forbid_product (p:=7) (r:=217771) (q:=27439147) (l:=329761) D (by norm_num1) batchPrime217771 (by decide) (by decide) batchPrime329761 (by decide) (@stop329761) orm eq
  · rw [h1];decide +kernel
  · rw [show 7*217771=1524397 by decide,h1,h2];decide +kernel
private theorem stop4397 : Forbidden 4397 := block_residue batchPrime4397 (by decide) (by decide) (by decide)
private theorem bad7584157 {n R : ℕ} {S : Finset ℕ} (D : Data n S) (orm : R∈ordinary n S) (eq : block 7584157=136514827*R) : False := by
  have h1 : (2:ZMod 4397)^1083451=(1508:ℕ) := residue (fuel:=21) (by decide) (by decide +kernel)
  have h2 : (2:ZMod 4397)^7584157=(3072:ℕ) := residue (fuel:=23) (by decide) (by decide +kernel)
  apply forbid_product (p:=7) (r:=1083451) (q:=136514827) (l:=4397) D (by norm_num1) batchPrime1083451 (by decide) (by decide) batchPrime4397 (by decide) (@stop4397) orm eq
  · rw [h1];decide +kernel
  · rw [show 7*1083451=7584157 by decide,h1,h2];decide +kernel
private theorem stop1301 : Forbidden 1301 := block_residue batchPrime1301 (by decide) (by decide) (by decide)
private theorem bad29216929 {n R : ℕ} {S : Finset ℕ} (D : Data n S) (orm : R∈ordinary n S) (eq : block 29216929=525904723*R) : False := by
  have h1 : (2:ZMod 1301)^4173847=(1191:ℕ) := residue (fuel:=22) (by decide) (by decide +kernel)
  have h2 : (2:ZMod 1301)^29216929=(912:ℕ) := residue (fuel:=25) (by decide) (by decide +kernel)
  apply forbid_product (p:=7) (r:=4173847) (q:=525904723) (l:=1301) D (by norm_num1) batchPrime4173847 (by decide) (by decide) batchPrime1301 (by decide) (@stop1301) orm eq
  · rw [h1];decide +kernel
  · rw [show 7*4173847=29216929 by decide,h1,h2];decide +kernel
theorem impossible {n d q R : ℕ} {S : Finset ℕ} (D : Data n S)
    (mem : (d,q)∈exceptionalRows S) (orm : R∈ordinary n S) (eq : block d=q*R) : False := by
  unfold exceptionalRows at mem
  split at mem
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact bad1524397 D orm eq
    · exact bad29216929 D orm eq
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact bad1524397 D orm eq
    · exact bad7584157 D orm eq
end FivePairComplementChecks
#print axioms FivePairComplementChecks.impossible
