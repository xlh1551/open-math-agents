import FiveNoFiveIndices2
namespace FiveNoFive
theorem exp11 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 11∈S) : 2∣n.factorization 11 := by
  have h1 := all_repeated_even D pm
  omega
theorem exp17 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 17∈S) : 4∣n.factorization 17 := by
  have h1 := all_repeated_even D pm
  have h2 : 4∣n.factorization 17 := by
    by_contra no
    exact level17_1 D pm (n.factorization 17/2) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h2
theorem exp19 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 19∈S) : 256∣n.factorization 19 := by
  have h1 := all_repeated_even D pm
  have h2 : 4∣n.factorization 19 := by
    by_contra no
    exact level19_1 D pm (n.factorization 19/2) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h3 : 8∣n.factorization 19 := by
    by_contra no
    exact level19_2 D pm (n.factorization 19/4) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h4 : 16∣n.factorization 19 := by
    by_contra no
    exact level19_3 D pm (n.factorization 19/8) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h5 : 32∣n.factorization 19 := by
    by_contra no
    exact level19_4 D pm (n.factorization 19/16) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h6 : 64∣n.factorization 19 := by
    by_contra no
    exact level19_5 D pm (n.factorization 19/32) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h7 : 128∣n.factorization 19 := by
    by_contra no
    exact level19_6 D pm (n.factorization 19/64) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h8 : 256∣n.factorization 19 := by
    by_contra no
    exact level19_7 D pm (n.factorization 19/128) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h8
theorem exp41 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 41∈S) : 16∣n.factorization 41 := by
  have h1 := all_repeated_even D pm
  have h2 : 4∣n.factorization 41 := by
    by_contra no
    exact level41_1 D pm (n.factorization 41/2) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h3 : 8∣n.factorization 41 := by
    by_contra no
    exact level41_2 D pm (n.factorization 41/4) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h4 : 16∣n.factorization 41 := by
    by_contra no
    exact level41_3 D pm (n.factorization 41/8) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h4
theorem exp53 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 53∈S) : 32∣n.factorization 53 := by
  have h1 := all_repeated_even D pm
  have h2 : 4∣n.factorization 53 := by
    by_contra no
    exact level53_1 D pm (n.factorization 53/2) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h3 : 8∣n.factorization 53 := by
    by_contra no
    exact level53_2 D pm (n.factorization 53/4) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h4 : 16∣n.factorization 53 := by
    by_contra no
    exact level53_3 D pm (n.factorization 53/8) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h5 : 32∣n.factorization 53 := by
    by_contra no
    exact level53_4 D pm (n.factorization 53/16) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h5
theorem exp79 {n : ℕ} {S : Finset ℕ} (D : Data n S) (pm : 79∈S) : 256∣n.factorization 79 := by
  have h1 := all_repeated_even D pm
  have h2 : 4∣n.factorization 79 := by
    by_contra no
    exact level79_1 D pm (n.factorization 79/2) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h3 : 8∣n.factorization 79 := by
    by_contra no
    exact level79_2 D pm (n.factorization 79/4) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h4 : 16∣n.factorization 79 := by
    by_contra no
    exact level79_3 D pm (n.factorization 79/8) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h5 : 32∣n.factorization 79 := by
    by_contra no
    exact level79_4 D pm (n.factorization 79/16) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h6 : 64∣n.factorization 79 := by
    by_contra no
    exact level79_5 D pm (n.factorization 79/32) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h7 : 128∣n.factorization 79 := by
    by_contra no
    exact level79_6 D pm (n.factorization 79/64) (Nat.odd_iff.mpr (by omega)) (by omega)
  have h8 : 256∣n.factorization 79 := by
    by_contra no
    exact level79_7 D pm (n.factorization 79/128) (Nat.odd_iff.mpr (by omega)) (by omega)
  exact h8
def excludedIndices : List ℕ := [13,19,73,97,103,157,163,181,193,211,223,229,241,271,283,307,331,337,349,367,373,379,397,409,421,439,463,487,499,523,541,571,577,601,607,631,661,673,691,709,727,733,751,757,769,787,811,823,829,853,859,877,883,907,919,937,967,991,997,1009,1021,1033,1039,1051,1063,1069,1087,1093,1129,1153,1171,1201,1213,1231,1237,1249,1279,1291,1297,1303,1381,1399,1423,1429,1447,1459,1483,1489,1531,1567,1579,1609,1621,1627,1669,1699,1789,1933,2029,2203,2221,2239,2251,2281,2341,2347,2377,2551,2689,2707,2719,2767,2851]
theorem checked_indices : ∀d∈excludedIndices, BadIndex d := by
  intro d hd
  simp only [excludedIndices,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact index13
  · exact index19
  · exact index73
  · exact index97
  · exact index103
  · exact index157
  · exact index163
  · exact index181
  · exact index193
  · exact index211
  · exact index223
  · exact index229
  · exact index241
  · exact index271
  · exact index283
  · exact index307
  · exact index331
  · exact index337
  · exact index349
  · exact index367
  · exact index373
  · exact index379
  · exact index397
  · exact index409
  · exact index421
  · exact index439
  · exact index463
  · exact index487
  · exact index499
  · exact index523
  · exact index541
  · exact index571
  · exact index577
  · exact index601
  · exact index607
  · exact index631
  · exact index661
  · exact index673
  · exact index691
  · exact index709
  · exact index727
  · exact index733
  · exact index751
  · exact index757
  · exact index769
  · exact index787
  · exact index811
  · exact index823
  · exact index829
  · exact index853
  · exact index859
  · exact index877
  · exact index883
  · exact index907
  · exact index919
  · exact index937
  · exact index967
  · exact index991
  · exact index997
  · exact index1009
  · exact index1021
  · exact index1033
  · exact index1039
  · exact index1051
  · exact index1063
  · exact index1069
  · exact index1087
  · exact index1093
  · exact index1129
  · exact index1153
  · exact index1171
  · exact index1201
  · exact index1213
  · exact index1231
  · exact index1237
  · exact index1249
  · exact index1279
  · exact index1291
  · exact index1297
  · exact index1303
  · exact index1381
  · exact index1399
  · exact index1423
  · exact index1429
  · exact index1447
  · exact index1459
  · exact index1483
  · exact index1489
  · exact index1531
  · exact index1567
  · exact index1579
  · exact index1609
  · exact index1621
  · exact index1627
  · exact index1669
  · exact index1699
  · exact index1789
  · exact index1933
  · exact index2029
  · exact index2203
  · exact index2221
  · exact index2239
  · exact index2251
  · exact index2281
  · exact index2341
  · exact index2347
  · exact index2377
  · exact index2551
  · exact index2689
  · exact index2707
  · exact index2719
  · exact index2767
  · exact index2851
end FiveNoFive
