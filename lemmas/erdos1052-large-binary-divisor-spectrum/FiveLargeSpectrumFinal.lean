import FiveAllPowerPairs
import FiveSevenFreeSpectrum
namespace FiveLargeDivisorSpectrum
open FiveNoFive FivePairPowers Finset

theorem all_spectrum {n b : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (ba : b∣padicValNat 2 n) :
    (highOrderIndices b).card+(powerPairs b).card≤(largeBinary b).card := by
  have h := count_from (E:=∅) D ba (fun p r i j pp rp ne p4 r4 db _ =>
    FiveAllPowerPairs.two_large D big h13 pp rp ne p4 r4 (db.trans ba))
  simpa using h

theorem all_weighted {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ba : b∣padicValNat 2 n) :
    b.divisors.card+pairWeight b≤(if 7∣b then 2 else 1)+(largeBinary b).card := by
  split
  · have a := all_spectrum D big h13 ba
    have h := weight_le_card (Nat.pos_of_dvd_of_pos ba (show 0<padicValNat 2 n by omega)).ne'
    have m := misses b
    omega
  · rename_i h
    exact seven_free D big h13 ba h
end FiveLargeDivisorSpectrum
#print axioms FiveLargeDivisorSpectrum.all_spectrum
#print axioms FiveLargeDivisorSpectrum.all_weighted
