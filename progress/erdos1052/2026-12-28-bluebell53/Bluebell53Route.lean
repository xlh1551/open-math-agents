import Bluebell53Buckets

namespace FiveSeedForest

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

/-- Only three terminal pairs need path selectors. -/
def blbBusy (x h : ℕ) : Bool :=
  (x == 78295126882229324171621603961650333799562088087141940861319477 && h == 22) ||
  (x == 2378914408226694799693763792056183264049041875160298607714553962469 && h == 21) ||
  (x == 67997805902350664923676355711700566224744465618096490167962597 && h == 22)

def blbSpecial (p : ℕ) : Bool :=
  p == 2166721 || p == 2493877 || p == 2650537 || p == 3245401

def blbFirst (s _x _h d p : ℕ) : Bool :=
  (d != 3) || (!blbSpecial p && blbA p == s)

def blbSecond (s _x _h d p : ℕ) : Bool :=
  (d != 3 || blbSpecial p) && (d != 2 || blbB p == s)

def blbOrdinary : Bool :=
  blbEarly (fun _ => true) (fun x h => !blbBusy x h) (fun _ _ _ _ => true)

def blbMajor (s : ℕ) : Bool :=
  blbEarly (fun _ => true) blbBusy (blbFirst s)

def blbMinor (s : ℕ) : Bool :=
  blbEarly (fun _ => true) blbBusy (blbSecond s)

theorem blb_first (x h : ℕ) (path : ℕ → ℕ) (other : blbSpecial (path 3) = false) :
    ∀ d < 4, blbFirst (blbA (path 3)) x h d (path d) = true := by
  intro d _
  by_cases eq : d = 3
  · simp [blbFirst, eq, other]
  simp [blbFirst, eq]

#print axioms blb_first

theorem blb_second (x h : ℕ) (path : ℕ → ℕ) (special : blbSpecial (path 3) = true) :
    ∀ d < 4, blbSecond (blbB (path 2)) x h d (path d) = true := by
  intro d _
  by_cases first : d = 3
  · simp [blbSecond, first, special]
  by_cases second : d = 2
  · simp [blbSecond, second]
  simp [blbSecond, first, second]

#print axioms blb_second

/-- Every path at a busy terminal is covered by a first-prime piece
or, for the four selected first primes, by a second-prime piece.
No restrictions on the catalogue numerators or the path are assumed. -/
theorem blb_route (ordinary : blbOrdinary = true)
    (major : ∀ s < 8, blbMajor s = true)
    (minor : ∀ s < 16, blbMinor s = true) : blbCover := by
  intro u x h path
  cases busy : blbBusy x h with
  | false =>
    exact ⟨fun _ => true, fun a b => !blbBusy a b, fun _ _ _ _ => true,
      ordinary, rfl, by simp [busy], fun _ _ => rfl⟩
  | true =>
    cases special : blbSpecial (path 3) with
    | false =>
      exact ⟨fun _ => true, blbBusy, blbFirst (blbA (path 3)),
        major _ (blb_a (path 3)), rfl, busy, blb_first x h path special⟩
    | true =>
      exact ⟨fun _ => true, blbBusy, blbSecond (blbB (path 2)),
        minor _ (blb_b (path 2)), rfl, busy, blb_second x h path special⟩

#print axioms blb_route

end FiveSeedForest
