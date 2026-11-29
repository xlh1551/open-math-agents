import FiveBothFurtherExclusions
namespace FiveBothCollisions
open FiveNoFive
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
set_option maxRecDepth 10000
set_option maxHeartbeats 18000000
private theorem batchPrime5503 : Nat.Prime 5503 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13) (fs:=[(2,1),(3,1),(7,1),(131,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime523 : Nat.Prime 523 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,1),(3,2),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime6277 : Nat.Prime 6277 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(3,1),(523,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime523
private theorem batchPrime12553 : Nat.Prime 12553 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=14) (fs:=[(2,3),(3,1),(523,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime523
private theorem batchPrime26161 : Nat.Prime 26161 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=15) (fs:=[(2,4),(3,1),(5,1),(109,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1069 : Nat.Prime 1069 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=11) (fs:=[(2,2),(3,1),(89,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime2386009 : Nat.Prime 2386009 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=22) (fs:=[(2,3),(3,2),(31,1),(1069,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1069
private theorem batchPrime57264217 : Nat.Prime 57264217 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=26) (fs:=[(2,3),(3,1),(2386009,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime2386009
private theorem batchPrime89797 : Nat.Prime 89797 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=17) (fs:=[(2,2),(3,1),(7,1),(1069,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1069
private theorem batchPrime75429481 : Nat.Prime 75429481 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=27) (fs:=[(2,3),(3,1),(5,1),(7,1),(89797,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime89797
private theorem batchPrime1916641 : Nat.Prime 1916641 := by
  apply FermatIndexClosure.prime_certificate (a:=17) (fuel:=21) (fs:=[(2,5),(3,2),(5,1),(11,3)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime80498923 : Nat.Prime 80498923 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=27) (fs:=[(2,1),(3,1),(7,1),(1916641,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime1916641
private theorem batchPrime557 : Nat.Prime 557 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,2),(139,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime1327 : Nat.Prime 1327 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,1),(13,1),(17,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime8869669 : Nat.Prime 8869669 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=24) (fs:=[(2,2),(3,1),(557,1),(1327,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime557
  · exact batchPrime1327
private theorem batchPrime425744113 : Nat.Prime 425744113 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=29) (fs:=[(2,4),(3,1),(8869669,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime8869669
private theorem batchPrime515089 : Nat.Prime 515089 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=19) (fs:=[(2,4),(3,2),(7,2),(73,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime692279617 : Nat.Prime 692279617 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=30) (fs:=[(2,6),(3,1),(7,1),(515089,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime515089
private theorem batchPrime5003 : Nat.Prime 5003 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,1),(41,1),(61,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem batchPrime32149279 : Nat.Prime 32149279 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=25) (fs:=[(2,1),(3,3),(7,1),(17,1),(5003,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime5003
private theorem batchPrime771582697 : Nat.Prime 771582697 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=30) (fs:=[(2,3),(3,1),(32149279,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z zm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at zm
  rcases zm with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact batchPrime32149279

theorem no_two_sources {n p q r : ℕ} {S : Finset ℕ} (D : Data n S)
    (pp : p.Prime) (qp : q.Prime) (p2 : p≠2) (q2 : q≠2)
    (ps : outside p) (qs : outside q) (pn : p∣n) (qn : q∣n) (ne : p≠q)
    (rp : r.Prime) (r2 : r≠2) (rs : outside r) (xp : r∣p+1) (xq : r∣q+1) : False := by
  apply separated D (Nat.mem_primeFactors.mpr ⟨pp,pn,D.perfect.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩) ne rp r2 (outside_actual D rs)
  · simpa [simple D pp p2 pn (outside_actual D ps),Nat.add_comm] using xp
  · simpa [simple D qp q2 qn (outside_actual D qs),Nat.add_comm] using xq

theorem no_binary_source {n q r : ℕ} {S : Finset ℕ} (D : Data n S)
    (qp : q.Prime) (q2 : q≠2) (qs : outside q) (qn : q∣n)
    (rp : r.Prime) (r2 : r≠2) (rs : outside r) (hit : r∣2^(padicValNat 2 n)+1) (xq : r∣q+1) : False := by
  apply separated D (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect D.perfect,D.perfect.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩) (Ne.symm q2) rp r2 (outside_actual D rs)
  · simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm] using hit
  · simpa [simple D qp q2 qn (outside_actual D qs),Nat.add_comm] using xq

theorem cannot_pair {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (lo : 43∣2^(padicValNat 2 n)+1) (hi : 692279617∣2^(padicValNat 2 n)+1) : False :=
  no_binary_source D batchPrime692279617 (by decide) (by decide) (to_n batchPrime692279617 (by decide) (hi.trans (seed D)))
    (by norm_num1 : Nat.Prime 43) (by decide) (by decide) lo (by decide)
theorem bad628579 : BadIndex 628579 := by
  intro n S D dv
  have h75429481 : 75429481∣n := to_n batchPrime75429481 (by decide) (((power_div (q:=75429481) (b:=2) (k:=628579) (fuel:=20) (by decide) (by decide) (by decide +kernel)).trans (binary_lift D dv)).trans (seed D))
  exact no_binary_source D batchPrime75429481 (by decide) (by decide) h75429481 (by norm_num1) (by decide) (by decide) ((power_div (q:=43) (b:=2) (k:=628579) (fuel:=20) (by decide) (by decide) (by decide +kernel)).trans (binary_lift D dv)) (by decide)
theorem bad2386009 : BadIndex 2386009 := by
  intro n S D dv
  have h57264217 : 57264217∣n := to_n batchPrime57264217 (by decide) (((power_div (q:=57264217) (b:=2) (k:=2386009) (fuel:=22) (by decide) (by decide) (by decide +kernel)).trans (binary_lift D dv)).trans (seed D))
  have h5503 : 5503∣n := ordinary_successor D batchPrime57264217 (by decide) (outside_actual D (by decide)) h57264217 batchPrime5503 (by decide) (by decide)
  exact no_two_sources (r:=43) D batchPrime5503 batchPrime57264217 (by decide) (by decide) (by decide) (by decide) h5503 h57264217 (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
theorem bad8869669 : BadIndex 8869669 := by
  intro n S D dv
  have h425744113 : 425744113∣n := to_n batchPrime425744113 (by decide) (((power_div (q:=425744113) (b:=2) (k:=8869669) (fuel:=24) (by decide) (by decide) (by decide +kernel)).trans (binary_lift D dv)).trans (seed D))
  have h26161 : 26161∣n := ordinary_successor D batchPrime425744113 (by decide) (outside_actual D (by decide)) h425744113 batchPrime26161 (by decide) (by decide)
  exact no_two_sources (r:=103) D batchPrime26161 batchPrime425744113 (by decide) (by decide) (by decide) (by decide) h26161 h425744113 (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
theorem bad13416487 : BadIndex 13416487 := by
  intro n S D dv
  have h80498923 : 80498923∣n := to_n batchPrime80498923 (by decide) (((power_div (q:=80498923) (b:=2) (k:=13416487) (fuel:=24) (by decide) (by decide) (by decide +kernel)).trans (binary_lift D dv)).trans (seed D))
  exact no_binary_source D batchPrime80498923 (by decide) (by decide) h80498923 (by norm_num1) (by decide) (by decide) ((power_div (q:=43) (b:=2) (k:=13416487) (fuel:=24) (by decide) (by decide) (by decide +kernel)).trans (binary_lift D dv)) (by decide)
theorem bad32149279 : BadIndex 32149279 := by
  intro n S D dv
  have h771582697 : 771582697∣n := to_n batchPrime771582697 (by decide) (((power_div (q:=771582697) (b:=2) (k:=32149279) (fuel:=25) (by decide) (by decide) (by decide +kernel)).trans (binary_lift D dv)).trans (seed D))
  have h12553 : 12553∣n := ordinary_successor D batchPrime771582697 (by decide) (outside_actual D (by decide)) h771582697 batchPrime12553 (by decide) (by decide)
  have h6277 : 6277∣n := ordinary_successor D batchPrime12553 (by decide) (outside_actual D (by decide)) h12553 batchPrime6277 (by decide) (by decide)
  exact no_two_sources (r:=73) D batchPrime6277 batchPrime771582697 (by decide) (by decide) (by decide) (by decide) h6277 h771582697 (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide)
end FiveBothCollisions
#print axioms FiveBothCollisions.cannot_pair
#print axioms FiveBothCollisions.bad628579
#print axioms FiveBothCollisions.bad2386009
#print axioms FiveBothCollisions.bad8869669
#print axioms FiveBothCollisions.bad13416487
#print axioms FiveBothCollisions.bad32149279
