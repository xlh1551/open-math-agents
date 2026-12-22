import StarwortBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α δ : ℤ} {S : ℕ → Finset ℕ}

theorem starwort_record (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k)
    (split : u=2*w+t) (size : δ.natAbs≤2^L) (md : (q:ℤ) ≡ δ [ZMOD 2^w]) :
    324*Nat.log 2 (w/(g+t+1))≤16888+295*(L+5) := by
  have odd : Odd t := by
    have := (kale_ginger H).2.1
    exact Nat.odd_iff.mpr (by omega)
  exact starwort_bound bad (wattle_ivy H.witness.path) H.witness.lower H.grade H.oq H.scale
    H.upper split odd size md

theorem starwort_prime (bad : PoppyBad e d) (ep : e.Prime) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    ∃ m q k, GingerRecord e d j h u g m q k ∧
      ∀ (w t L : ℕ) (δ : ℤ), u=2*w+t → δ.natAbs≤2^L →
      (q:ℤ) ≡ δ [ZMOD 2^w] →
      324*Nat.log 2 (w/(g+t+1))≤16888+295*(L+5) := by
  intro j h u g
  have keep := bad
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨m,q,k,H⟩ := ginger_data D free ep fail
  exact ⟨m,q,k,H,fun _ _ _ _ split size md => starwort_record keep H split size md⟩

#print axioms starwort_record
#print axioms starwort_prime

end FiveSeedForest
