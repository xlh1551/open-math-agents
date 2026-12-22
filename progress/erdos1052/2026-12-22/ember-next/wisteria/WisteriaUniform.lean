import WisteriaQuadratic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem wisteria_mono (lim : WisteriaQuadratic Q D K) (dx : D≤X) (ky : K≤Y) :
    WisteriaQuadratic Q X Y := by
  intro α β t e d w r bad large ha hb hc quad
  exact (lim α β t e d w r bad large ha hb hc quad).imp
    (fun h => h.trans (Nat.add_le_add (Nat.mul_le_mul_right r dx) ky))
    (fun h => h.trans_le (Nat.mul_le_mul_right w (Nat.succ_le_succ dx)))

theorem wisteria_uniform (P : ℕ) :
    ∃ D K : ℕ, ∀ Q : ℕ, Q≤P → Odd Q → 1<Q → WisteriaQuadratic Q D K := by
  have all : ∀ Q : ℕ, ∃ D K : ℕ, Odd Q → 1<Q → WisteriaQuadratic Q D K := by
    intro Q
    by_cases good : Odd Q ∧ 1<Q
    · obtain ⟨p,pp,pq⟩ := Nat.exists_prime_and_dvd good.2.ne'
      obtain ⟨K,lim⟩ := wisteria_quadratic good.1 pp pq
      exact ⟨_,K,fun _ _ => lim⟩
    exact ⟨0,0,fun h k => (good ⟨h,k⟩).elim⟩
  choose F G h using all
  let S := Finset.range (P+1)
  refine ⟨S.sup F,S.sup G,?_⟩
  intro Q small odd gt
  have mem : Q∈S := mem_range.mpr (by omega)
  exact wisteria_mono (h Q odd gt) (le_sup (f:=F) mem) (le_sup (f:=G) mem)

#print axioms wisteria_mono
#print axioms wisteria_uniform

end FiveSeedForest
