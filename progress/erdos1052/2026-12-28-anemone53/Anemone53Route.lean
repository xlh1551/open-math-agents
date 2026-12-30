import Anagallis53Complete

namespace FiveSeedForest

set_option maxHeartbeats 12000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Numerical routing constants only. The proof covers every possible
pair of early and terminal states, even if no such pair is reachable. -/
def aemFocus (u : ℕ) : Bool :=
  u == 3713089384718542288192887878103017868440149927270053523069 ||
  u == 3265426320316525177112299452043639062416569549449136291501 ||
  u == 41708266708043810152949204762806305802357099341835976781993337

def aemOther (b : ℕ → ℕ) (s : ℕ) : Bool :=
  anxEarly 18 (2^107) 5 13 (fun u => !aemFocus u && b u == s)
    (fun _ _ => true) (fun _ _ _ _ => true)

def aemOrdinary (s : Bool) : Bool :=
  anxEarly 18 (2^107) 5 13 aemFocus
    (fun x h => !alyBusy x h && ((x/856%3 == 2) == s)) (fun _ _ _ _ => true)

def aemMajor (s : ℕ) : Bool :=
  anxEarly 18 (2^107) 5 13 aemFocus alyBusy
    (alyFirst 3 2166721 (fun p => p/1214%6) s)

def aemMinor (s : ℕ) : Bool :=
  anxEarly 18 (2^107) 5 13 aemFocus alyBusy
    (alySecond 3 2166721 (fun q => q/2898%3) s)

/-- Outside the three focused prefixes the terminal gate admits all
states. Inside, split at the terminal gate before looking at the path.
The first two selected minima have indices 4 and 3. -/
theorem aem_route (b : ℕ → ℕ)
    (other : ∀ u, aemOther b (b u) = true)
    (ordinary : ∀ s, aemOrdinary s = true)
    (major : ∀ s < 6, aemMajor s = true)
    (minor : ∀ s < 3, aemMinor s = true) :
    anxCover 18 (2^107) 5 13 := by
  intro u x h path
  cases front : aemFocus u with
  | false =>
    exact ⟨fun t => !aemFocus t && b t == b u, fun _ _ => true, fun _ _ _ _ => true,
      other u, by simp [front], rfl, fun _ _ => rfl⟩
  | true =>
    cases busy : alyBusy x h with
    | false =>
      exact ⟨aemFocus, fun y k => !alyBusy y k && ((y/856%3 == 2) == (x/856%3 == 2)),
        fun _ _ _ _ => true, ordinary (x/856%3 == 2), front, by simp [busy], fun _ _ => rfl⟩
    | true =>
      by_cases first : path 4 = 2166721
      · exact ⟨aemFocus, alyBusy, alySecond 3 2166721 (fun q => q/2898%3) (path 3/2898%3),
          minor (path 3/2898%3) (Nat.mod_lt _ (by decide)), front, busy,
          aly_second x h 3 2166721 (fun q => q/2898%3) path first⟩
      exact ⟨aemFocus, alyBusy, alyFirst 3 2166721 (fun p => p/1214%6) (path 4/1214%6),
        major (path 4/1214%6) (Nat.mod_lt _ (by decide)), front, busy,
        aly_first x h 3 2166721 (fun p => p/1214%6) path first⟩

#print axioms aem_route

end FiveSeedForest
