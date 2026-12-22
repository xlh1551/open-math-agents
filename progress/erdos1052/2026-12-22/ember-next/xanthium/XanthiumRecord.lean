import XanthiumSize

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem xanthium_record (bad : PoppyBad e d) (H : GingerRecord e d (bayWidth d) h u g m q k)
    (res : e%6=1) (short : u≤Nat.log 2 e+b)
    (form : e+c=A*2^a) (cm : c≤B) (amp : 1≤A)
    (eq : P=(B+1)*2^(b+1)+3) (large : B+1+8*P+6*(D+1)≤a)
    (uniform : ∀ Q : ℕ, Q≤P → Odd Q → 1<Q → WisteriaQuadratic Q D K) :
    a≤(2*D+1)*(u-a)+(2*D*(P+3)+2*K+3) ∧ a≤u := by
  obtain ⟨low,ae,au,ac⟩ := xanthium_size (by omega) cm amp form H.dist
  refine ⟨?_,au⟩
  by_cases fits : u-a+3≤a
  · let r := u-a
    let w := (a-r-3)/2
    have range : u=a+r := by unfold r;omega
    have split : a=2*w+r+3 := by
      have := H.witness.lower.split
      unfold w r
      omega
    have aux := xenon_limit H.witness (by omega) short
    obtain ⟨qp,kp⟩ := xanthium_cover (k:=k) cm (by rw [pow_succ];omega) eq
    have odd : Odd (c*k+3) := by
      have := hyssop_even H
      apply Nat.odd_iff.mpr
      rw [Nat.add_mod,Nat.mul_mod,show k%2=0 by omega,mul_zero]
      decide
    have shape := valerian_shape H.witness.eq form range split
    have quad := valerian_quad H.witness.lower range split
    have lim := xanthium_apply (uniform _ qp odd (by omega)) bad (by omega) ac kp qp shape quad
    have wide : e≤3*bayWidth d := by
      have := (quill_facts bad).2.2.2.1
      unfold elmDistance at this
      omega
    have fit := valerian_large (K:=D+1) (w:=w) (by omega) (by omega) low wide (by omega)
    have le := lim.resolve_right (by omega)
    change w≤D*(r+(P+3))+K at le
    change a≤(2*D+1)*r+_
    rw [mul_add] at le
    rw [add_mul,one_mul,mul_assoc,mul_assoc]
    omega
  rw [add_mul,one_mul]
  omega

#print axioms xanthium_record

end FiveSeedForest
