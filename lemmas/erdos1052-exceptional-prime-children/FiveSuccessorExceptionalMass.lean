import FiveSuccessorExactChildren
import FiveSuccessorAllExceptions
import FiveBinarySimultaneous
namespace FiveSuccessorCatalog
open FiveNoFive FiveBothOrders FivePrimeComplements FivePrimeComplementRule FermatSquarefree Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000
private theorem batchPrime7321 : Nat.Prime 7321 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=13) (fs:=[(2,3),(3,1),(5,1),(61,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime746743 : Nat.Prime 746743 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=20) (fs:=[(2,1),(3,1),(17,1),(7321,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime7321
private theorem batchPrime22402291 : Nat.Prime 22402291 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=25) (fs:=[(2,1),(3,1),(5,1),(746743,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime746743
private theorem batchPrime7873 : Nat.Prime 7873 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=13) (fs:=[(2,6),(3,1),(41,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime2550853 : Nat.Prime 2550853 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=22) (fs:=[(2,2),(3,4),(7873,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime7873
private theorem batchPrime413238187 : Nat.Prime 413238187 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=29) (fs:=[(2,1),(3,4),(2550853,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2550853
private theorem batchPrime3730777 : Nat.Prime 3730777 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=22) (fs:=[(2,3),(3,1),(7,1),(53,1),(419,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime67153987 : Nat.Prime 67153987 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=27) (fs:=[(2,1),(3,2),(3730777,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime3730777
private theorem batchPrime1377533 : Nat.Prime 1377533 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=21) (fs:=[(2,2),(13,1),(59,1),(449,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime8265199 : Nat.Prime 8265199 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=23) (fs:=[(2,1),(3,1),(1377533,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1377533
private theorem batchPrime247955971 : Nat.Prime 247955971 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=28) (fs:=[(2,1),(3,1),(5,1),(8265199,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime8265199
private theorem batchPrime1249 : Nat.Prime 1249 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=11) (fs:=[(2,5),(3,1),(13,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime59494867 : Nat.Prime 59494867 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=26) (fs:=[(2,1),(3,1),(17,1),(467,1),(1249,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1249
private theorem batchPrime356969203 : Nat.Prime 356969203 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=29) (fs:=[(2,1),(3,1),(59494867,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime59494867
private theorem batchPrime1223 : Nat.Prime 1223 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=11) (fs:=[(2,1),(13,1),(47,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime103443787 : Nat.Prime 103443787 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=27) (fs:=[(2,1),(3,2),(37,1),(127,1),(1223,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1223
private theorem batchPrime620662723 : Nat.Prime 620662723 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=30) (fs:=[(2,1),(3,1),(103443787,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime103443787
private theorem batchPrime41887 : Nat.Prime 41887 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=16) (fs:=[(2,1),(3,2),(13,1),(179,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime166626487 : Nat.Prime 166626487 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=28) (fs:=[(2,1),(3,2),(13,1),(17,1),(41887,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime41887
private theorem batchPrime999758923 : Nat.Prime 999758923 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=30) (fs:=[(2,1),(3,1),(166626487,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime166626487

def catalogFactor : ℕ → ℕ
  | 746743 => 22402291
  | 2550853 => 413238187
  | 3730777 => 67153987
  | 8265199 => 247955971
  | 59494867 => 356969203
  | 103443787 => 620662723
  | 166626487 => 999758923
  | _ => 0
def smallMultiplier (p : ℕ) := if p=8265199 then 38 else 2
private theorem table {p : ℕ} (m : p∈sevenExceptions) :
    let q:=catalogFactor p
    let h:=smallMultiplier p
    32≤p ∧ p<2^28 ∧ q.Prime ∧ ¬q∣3 ∧ q≤1000000000 ∧ (p,q)∈survivors ∧
      0<h ∧ h≤38 ∧ 3*q*h≤2^35 ∧ splitTest p q h 1 ∧
        ∀R : ℕ,3*q*R=2^p+1 → (R+1).Coprime FiveBothPool.poolTree.product := by
  simp only [sevenExceptions,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,by decide,batchPrime22402291,by decide,by decide,by decide +kernel,by decide,by decide,by decide,by decide +kernel,fun _ => no_small746743⟩
  · exact ⟨by decide,by decide,batchPrime413238187,by decide,by decide,by decide +kernel,by decide,by decide,by decide,by decide +kernel,fun _ => no_small2550853⟩
  · exact ⟨by decide,by decide,batchPrime67153987,by decide,by decide,by decide +kernel,by decide,by decide,by decide,by decide +kernel,fun _ => no_small3730777⟩
  · exact ⟨by decide,by decide,batchPrime247955971,by decide,by decide,by decide +kernel,by decide,by decide,by decide,by decide +kernel,fun _ => no_small8265199⟩
  · exact ⟨by decide,by decide,batchPrime356969203,by decide,by decide,by decide +kernel,by decide,by decide,by decide,by decide +kernel,fun _ => no_small59494867⟩
  · exact ⟨by decide,by decide,batchPrime620662723,by decide,by decide,by decide +kernel,by decide,by decide,by decide,by decide +kernel,fun _ => no_small103443787⟩
  · exact ⟨by decide,by decide,batchPrime999758923,by decide,by decide,by decide +kernel,by decide,by decide,by decide,by decide +kernel,fun _ => no_small166626487⟩

theorem exceptional_child_mass {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (m : p∈exceptional (padicValNat 2 n)) :
    ∃R∈ordinary n S, 1000000000<R ∧ block p=catalogFactor p*R ∧
      R+1=smallMultiplier p*(∏r∈aboveBillion n S R,r) ∧
      ∀k : ℕ,(∀r∈aboveBillion n S R,r≤2^k) → p<35+k*(aboveBillion n S R).card := by
  classical
  obtain ⟨pf,hi,comp,few⟩:=mem_filter.mp m
  obtain ⟨pp,pa,_⟩:=Nat.mem_primeFactors.mp pf
  have ex:=seven_of_one_large D big h13 pp pa hi comp few
  obtain ⟨lo,pmax,qp,q3,small,row,hpos,hcap,coeff,split,nopool⟩:=table ex
  by_contra none
  have plenty:=two_of_no_product D big h13 pp lo pa qp q3 small row
  apply (show ¬2≤(large (block p).primeFactors billionThreshold).card by omega) (plenty ?_)
  intro R rm high eq
  have fac : 3*catalogFactor p*R=2^p+1 := by rw [Nat.mul_assoc,←eq,prime_block_formula pp (by omega)]
  obtain ⟨U,eu,cop,_⟩:=split_of_test pmax qp.pos hpos fac split
  have exactShift : R+1=smallMultiplier p*(∏r∈aboveBillion n S R,r) := by
    rw [full_child_product D big h13 rm high hcap hpos eu cop (nopool R fac),eu]
  exact none ⟨R,rm,high,eq,exactShift,fun _ hk => size_from_children fac exactShift (Nat.mul_pos (by decide) qp.pos) coeff hk⟩
end FiveSuccessorCatalog
#print axioms FiveSuccessorCatalog.exceptional_child_mass
