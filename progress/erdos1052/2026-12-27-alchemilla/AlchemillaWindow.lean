import AlchemillaCount
import AlchemillaMany
import AlchemillaFiber

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D H K L M N P R T X Y a b c d h i j k m n p q r s t u v w x y z : ℕ}

theorem alc_window (grid : AjgGrid (256*(m+1)*K+3) x P X Y)
    (big : B+L+N+16≤x) (mass : 2^(256*(m+1))≤x)
    (lower : 64*(m+1)*x≤s) (upper : s<256*(m+1)*x)
    (bottom : 2^s≤H) (top : H<2^(s+1)) :
    ∃ W : Finset ℕ, H^m≤W.card^(m+1) ∧
      (∀ E∈W, AjgEndpoint K B L N H E) ∧
      ∀ E∈W, ∀ F∈W, E<F → E+L<F := by
  have large : 16≤x := by omega
  have px := grid.lower
  obtain ⟨a,room,space,enough⟩ := alc_space large lower
  have two : 4≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2≤a by omega)
  let W := (alcPairs P X Y (2^a)).image (alcNorm P X Y)
  have many := alc_many grid large two (alc_bound grid large room)
  refine ⟨W,alc_count top enough many ?_,?_,?_⟩
  · intro E he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact alc_fiber grid large mass upper (alc_size grid large room space hz).2 (2^a)
  · intro E he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨above,under⟩ := alc_size grid large room space hz
    obtain ⟨phase,safe,gap⟩ := alc_point grid (by omega) hz
    exact ajg_endpoint big above under bottom phase safe gap (ajg_budget K L m s x (by omega) upper)
  intro E he F hf lt
  obtain ⟨z,_,rfl⟩ := mem_image.mp he
  obtain ⟨w,_,rfl⟩ := mem_image.mp hf
  exact alc_separate P X Y z w (by omega : L<P) lt

#print axioms alc_window

end FiveSeedForest
