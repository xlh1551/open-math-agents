import FiveSparseRows103

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem odd_binary_source {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (odd : Odd (padicValNat 2 n)) :
    ∀ p∈simple n, 3∣p+1 → 131073≤p := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,_,s4,_,_,_,_⟩ := facts hP (hK5 _) E
  have seed : 3∣2^(padicValNat 2 n)+1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  intro p pm edge
  exact (s4 3 Nat.prime_three (by decide) (by decide) seed p pm edge).elim

theorem no_103_when_five_two_mod_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2) :
    103∉simple n := by
  intro pm
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,_,_,_,_,_,s8⟩ := facts hP (hK5 _) E
  let j := n.factorization 5/4
  have eq : n.factorization 5=2*(2*j+1) := by dsimp [j];omega
  have seed : 13∣1+5^n.factorization 5 := by
    rw [eq,pow_mul,Nat.add_comm]
    exact (show 13∣5^2+1 by decide).trans (by simpa only [one_pow] using
      (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (5^2) 1)
  exact s8 13 (by decide) (by decide) (by decide) seed 103 pm (by decide)

def forbiddenBinaryIndices : Finset ℕ :=
  {2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32}

theorem core_of_binary_sieve {m : ℕ} (four : 4∣m)
    (sieve : ∀ r∈forbiddenBinaryIndices, m%2^(r+1)≠2^r) : 65536∣m := by
  have step {t : ℕ} (pos : 0<t) (dv : t∣m) (nt : m%(2*t)≠t) : 2*t∣m := by
    obtain ⟨k,rfl⟩ := dv
    by_cases ev : 2∣k
    · obtain ⟨u,rfl⟩ := ev;exact ⟨u,by ring⟩
    · have eq : t*k=t+(2*t)*(k/2) := calc
          t*k = t*(2*(k/2)+1) := congrArg (t*·) (by omega)
          _ = _ := by ring
      exact (nt (by rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)])).elim
  have h2 : 8∣m := step (t:=4) (by decide) four (sieve 2 (by decide +kernel))
  have h3 : 16∣m := step (t:=8) (by decide) h2 (sieve 3 (by decide +kernel))
  have h4 : 32∣m := step (t:=16) (by decide) h3 (sieve 4 (by decide +kernel))
  have h5 : 64∣m := step (t:=32) (by decide) h4 (sieve 5 (by decide +kernel))
  have h6 : 128∣m := step (t:=64) (by decide) h5 (sieve 6 (by decide +kernel))
  have h7 : 256∣m := step (t:=128) (by decide) h6 (sieve 7 (by decide +kernel))
  have h8 : 512∣m := step (t:=256) (by decide) h7 (sieve 8 (by decide +kernel))
  have h9 : 1024∣m := step (t:=512) (by decide) h8 (sieve 9 (by decide +kernel))
  have h10 : 2048∣m := step (t:=1024) (by decide) h9 (sieve 10 (by decide +kernel))
  have h11 : 4096∣m := step (t:=2048) (by decide) h10 (sieve 11 (by decide +kernel))
  have h12 : 8192∣m := step (t:=4096) (by decide) h11 (sieve 12 (by decide +kernel))
  have h13 : 16384∣m := step (t:=8192) (by decide) h12 (sieve 13 (by decide +kernel))
  have h14 : 32768∣m := step (t:=16384) (by decide) h13 (sieve 14 (by decide +kernel))
  have h15 : 65536∣m := step (t:=32768) (by decide) h14 (sieve 15 (by decide +kernel))
  exact h15

/-- In the large-exponent branch only one residue class of the binary
exponent survives when the exponent of five is two modulo four. -/
theorem binary_two_mod_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (sieve : ∀ r∈forbiddenBinaryIndices, padicValNat 2 n%2^(r+1)≠2^r)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) (res : n.factorization 5%4=2) :
    padicValNat 2 n%4=2 := by
  by_contra wrong
  have source : ∀ p∈simple n, 3∣p+1 → 131073≤p := by
    by_cases odd : Odd (padicValNat 2 n)
    · exact odd_binary_source h hs odd
    · rw [Nat.odd_iff] at odd
      exact large_binary_source h hs (core_of_binary_sieve (by omega) sieve)
  exact no_103_when_five_two_mod_four h hs res (force_103 h hs source big large)

end FiveLeafProduct
