import FiveNoFiveTenForced
namespace FiveNoFive
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
private theorem largePrime523 : Nat.Prime 523 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=10) (fs:=[(2,1),(3,2),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime156901 : Nat.Prime 156901 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=18) (fs:=[(2,2),(3,1),(5,2),(523,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime523
private theorem largePrime46146251 : Nat.Prime 46146251 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=26) (fs:=[(2,1),(5,4),(19,1),(29,1),(67,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime316955440822738177 : Nat.Prime 316955440822738177 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=59) (fs:=[(2,8),(3,2),(19,1),(156901,1),(46146251,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime156901
  · exact largePrime46146251
private theorem largePrime3671 : Nat.Prime 3671 := by
  apply FermatIndexClosure.prime_certificate (a:=13) (fuel:=12) (fs:=[(2,1),(5,1),(367,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime673 : Nat.Prime 673 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=10) (fs:=[(2,5),(3,1),(7,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime80761 : Nat.Prime 80761 := by
  apply FermatIndexClosure.prime_certificate (a:=11) (fuel:=17) (fs:=[(2,3),(3,1),(5,1),(673,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime673
private theorem largePrime1289 : Nat.Prime 1289 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=11) (fs:=[(2,3),(7,1),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime10313 : Nat.Prime 10313 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=14) (fs:=[(2,3),(1289,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact largePrime1289
private theorem largePrime1087 : Nat.Prime 1087 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=11) (fs:=[(2,1),(3,1),(181,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime4349 : Nat.Prime 4349 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=13) (fs:=[(2,2),(1087,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact largePrime1087
private theorem largePrime8699 : Nat.Prime 8699 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=14) (fs:=[(2,1),(4349,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact largePrime4349
private theorem largePrime30707471 : Nat.Prime 30707471 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=25) (fs:=[(2,1),(5,1),(353,1),(8699,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime8699
private theorem largePrime61414943 : Nat.Prime 61414943 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=26) (fs:=[(2,1),(30707471,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (by norm_num1)
  · exact largePrime30707471
private theorem largePrime234850742033 : Nat.Prime 234850742033 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=38) (fs:=[(2,4),(239,1),(61414943,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime61414943
private theorem largePrime15939757728663263586608161 : Nat.Prime 15939757728663263586608161 := by
  apply FermatIndexClosure.prime_certificate (a:=26) (fuel:=84) (fs:=[(2,5),(3,1),(5,1),(7,1),(17,1),(29,2),(137,1),(10313,1),(234850742033,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime10313
  · exact largePrime234850742033
private theorem largePrime31879515457326527173216321 : Nat.Prime 31879515457326527173216321 := by
  apply FermatIndexClosure.prime_certificate (a:=26) (fuel:=85) (fs:=[(2,6),(3,1),(5,1),(7,1),(17,1),(29,2),(137,1),(10313,1),(234850742033,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime10313
  · exact largePrime234850742033
private theorem largePrime1451 : Nat.Prime 1451 := by
  apply FermatIndexClosure.prime_certificate (a:=2) (fuel:=11) (fs:=[(2,1),(5,2),(29,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime218416129 : Nat.Prime 218416129 := by
  apply FermatIndexClosure.prime_certificate (a:=19) (fuel:=28) (fs:=[(2,10),(3,1),(7,2),(1451,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime1451
private theorem largePrime3391489 : Nat.Prime 3391489 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=22) (fs:=[(2,14),(3,2),(23,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime160201 : Nat.Prime 160201 := by
  apply FermatIndexClosure.prime_certificate (a:=7) (fuel:=18) (fs:=[(2,3),(3,2),(5,2),(89,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime11534473 : Nat.Prime 11534473 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=24) (fs:=[(2,3),(3,2),(160201,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime160201
private theorem largePrime692068381 : Nat.Prime 692068381 := by
  apply FermatIndexClosure.prime_certificate (a:=6) (fuel:=30) (fs:=[(2,2),(3,1),(5,1),(11534473,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime11534473
private theorem largePrime2383 : Nat.Prime 2383 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=12) (fs:=[(2,1),(3,1),(397,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime652943 : Nat.Prime 652943 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=20) (fs:=[(2,1),(137,1),(2383,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime2383
private theorem largePrime8745518543 : Nat.Prime 8745518543 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=34) (fs:=[(2,1),(37,1),(181,1),(652943,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime652943
private theorem largePrime268662329640961 : Nat.Prime 268662329640961 := by
  apply FermatIndexClosure.prime_certificate (a:=23) (fuel:=48) (fs:=[(2,11),(3,1),(5,1),(8745518543,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime8745518543
private theorem largePrime6761 : Nat.Prime 6761 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=13) (fs:=[(2,3),(5,1),(13,2)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime25759 : Nat.Prime 25759 := by
  apply FermatIndexClosure.prime_certificate (a:=3) (fuel:=15) (fs:=[(2,1),(3,5),(53,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
private theorem largePrime6279254532097 : Nat.Prime 6279254532097 := by
  apply FermatIndexClosure.prime_certificate (a:=5) (fuel:=43) (fs:=[(2,13),(3,1),(7,1),(13,1),(109,1),(25759,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact largePrime25759
private theorem largePrime2021377 : Nat.Prime 2021377 := by
  apply FermatIndexClosure.prime_certificate (a:=10) (fuel:=21) (fs:=[(2,11),(3,1),(7,1),(47,1)]) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro u mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
  · exact (by norm_num1)
theorem newLevel11x6 : BadLevel 11 6 := badLevel largePrime316955440822738177 (by decide) (power_div (fuel:=7) (by decide) (by decide) (by decide +kernel)) (block_step largePrime316955440822738177 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (block_residue (by norm_num1) (by decide) (by decide) (by decide) : Forbidden 251) : Forbidden 316955440822738177)
theorem newLevel11x9 : BadLevel 11 9 := level_divisor (v:=1578535964835518545627495431146947018052208210150401) (by decide +kernel) (by decide +kernel) (power_div (fuel:=10) (by decide) (by decide) (by decide +kernel))
theorem newLevel11x10 : BadLevel 11 10 := level_divisor (v:=42237203863381694192672035203997697) (by decide +kernel) (by decide +kernel) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel))
theorem newLevel19x12 : BadLevel 19 12 := level_divisor (v:=3141385388033) (by decide +kernel) (by decide +kernel) (power_div (fuel:=13) (by decide) (by decide) (by decide +kernel))
theorem newLevel41x4 : BadLevel 41 4 := badLevel largePrime31879515457326527173216321 (by decide) (power_div (fuel:=5) (by decide) (by decide) (by decide +kernel)) (block_step largePrime31879515457326527173216321 (by decide) (by decide) largePrime15939757728663263586608161 (by decide) (by decide) (block_step largePrime15939757728663263586608161 (by decide) (by decide) largePrime80761 (by decide) (by decide) (block_step largePrime80761 (by decide) (by decide) largePrime3671 (by decide) (by decide) (block_residue largePrime3671 (by decide) (by decide) (by decide) : Forbidden 3671) : Forbidden 80761) : Forbidden 15939757728663263586608161) : Forbidden 31879515457326527173216321)
theorem newLevel41x9 : BadLevel 41 9 := badLevel largePrime218416129 (by decide) (power_div (fuel:=10) (by decide) (by decide) (by decide +kernel)) (block_step largePrime218416129 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (block_residue (by norm_num1) (by decide) (by decide) (by decide) : Forbidden 5) : Forbidden 218416129)
theorem newLevel41x12 : BadLevel 41 12 := badLevel largePrime3391489 (by decide) (power_div (fuel:=13) (by decide) (by decide) (by decide +kernel)) (block_step largePrime3391489 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (block_residue (by norm_num1) (by decide) (by decide) (by decide) : Forbidden 5) : Forbidden 3391489)
theorem newLevel53x10 : BadLevel 53 10 := badLevel largePrime268662329640961 (by decide) (power_div (fuel:=11) (by decide) (by decide) (by decide +kernel)) (block_step largePrime268662329640961 (by decide) (by decide) largePrime692068381 (by decide) (by decide) (block_step largePrime692068381 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (block_residue (by norm_num1) (by decide) (by decide) (by decide) : Forbidden 71) : Forbidden 692068381) : Forbidden 268662329640961)
theorem newLevel53x11 : BadLevel 53 11 := level_divisor (v:=25995071489) (by decide +kernel) (by decide +kernel) (power_div (fuel:=12) (by decide) (by decide) (by decide +kernel))
theorem newLevel53x12 : BadLevel 53 12 := badLevel largePrime6279254532097 (by decide) (power_div (fuel:=13) (by decide) (by decide) (by decide +kernel)) (block_step largePrime6279254532097 (by decide) (by decide) largePrime6761 (by decide) (by decide) (block_residue largePrime6761 (by decide) (by decide) (by decide) : Forbidden 6761) : Forbidden 6279254532097)
theorem newLevel79x8 : BadLevel 79 8 := badLevel largePrime2021377 (by decide) (power_div (fuel:=9) (by decide) (by decide) (by decide +kernel)) (block_step largePrime2021377 (by decide) (by decide) (by norm_num1) (by decide) (by decide) (block_residue (by norm_num1) (by decide) (by decide) (by decide) : Forbidden 23) : Forbidden 2021377)
theorem newLevel79x11 : BadLevel 79 11 := level_divisor (v:=4476929) (by decide +kernel) (by decide +kernel) (power_div (fuel:=12) (by decide) (by decide) (by decide +kernel))
theorem raisedExp19 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 19∈S) : 8192∣n.factorization 19 := by
  have h12 := exp19_4096 D pm
  have h13 : 8192∣n.factorization 19 := by
    by_contra no
    exact newLevel19x12 D pm (n.factorization 19/4096) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h13
theorem raisedExp41 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 41∈S) : 8192∣n.factorization 41 := by
  have h4 := exp41 D pm
  have h5 : 32∣n.factorization 41 := by
    by_contra no
    exact newLevel41x4 D pm (n.factorization 41/16) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h6 : 64∣n.factorization 41 := by
    by_contra no
    exact extra41_5 D pm (n.factorization 41/32) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h7 : 128∣n.factorization 41 := by
    by_contra no
    exact level41_6 D pm (n.factorization 41/64) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h8 : 256∣n.factorization 41 := by
    by_contra no
    exact level41_7 D pm (n.factorization 41/128) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h9 : 512∣n.factorization 41 := by
    by_contra no
    exact level41_8 D pm (n.factorization 41/256) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h10 : 1024∣n.factorization 41 := by
    by_contra no
    exact newLevel41x9 D pm (n.factorization 41/512) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h11 : 2048∣n.factorization 41 := by
    by_contra no
    exact level41_10 D pm (n.factorization 41/1024) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h12 : 4096∣n.factorization 41 := by
    by_contra no
    exact level41_11 D pm (n.factorization 41/2048) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h13 : 8192∣n.factorization 41 := by
    by_contra no
    exact newLevel41x12 D pm (n.factorization 41/4096) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h13
theorem raisedExp53 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 53∈S) : 8192∣n.factorization 53 := by
  have h5 := exp53 D pm
  have h6 : 64∣n.factorization 53 := by
    by_contra no
    exact extra53_5 D pm (n.factorization 53/32) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h7 : 128∣n.factorization 53 := by
    by_contra no
    exact level53_6 D pm (n.factorization 53/64) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h8 : 256∣n.factorization 53 := by
    by_contra no
    exact level53_7 D pm (n.factorization 53/128) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h9 : 512∣n.factorization 53 := by
    by_contra no
    exact level53_8 D pm (n.factorization 53/256) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h10 : 1024∣n.factorization 53 := by
    by_contra no
    exact level53_9 D pm (n.factorization 53/512) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h11 : 2048∣n.factorization 53 := by
    by_contra no
    exact newLevel53x10 D pm (n.factorization 53/1024) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h12 : 4096∣n.factorization 53 := by
    by_contra no
    exact newLevel53x11 D pm (n.factorization 53/2048) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h13 : 8192∣n.factorization 53 := by
    by_contra no
    exact newLevel53x12 D pm (n.factorization 53/4096) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h13
theorem raisedExp79 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 79∈S) : 4096∣n.factorization 79 := by
  have h8 := exp79 D pm
  have h9 : 512∣n.factorization 79 := by
    by_contra no
    exact newLevel79x8 D pm (n.factorization 79/256) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h10 : 1024∣n.factorization 79 := by
    by_contra no
    exact extra79_9 D pm (n.factorization 79/512) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h11 : 2048∣n.factorization 79 := by
    by_contra no
    exact level79_10 D pm (n.factorization 79/1024) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h12 : 4096∣n.factorization 79 := by
    by_contra no
    exact newLevel79x11 D pm (n.factorization 79/2048) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h12
end FiveNoFive
