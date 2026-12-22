import HippeastrumBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem igf_reduce (bp : 0<B) (gt : B<z) (cap : z≤2^p)
    (res : d*B ≡ z [MOD 2^t]) (dv : B∣z) :
    ∃ x f, 1<x ∧ f≤p ∧ x≤2^(p-f) ∧ d ≡ x [MOD 2^(t-f)] := by
  obtain ⟨x,hx⟩ := dv
  obtain ⟨f,c,odd,he⟩ := Nat.exists_eq_two_pow_mul_odd bp.ne'
  have big : 1<x := by
    rw [hx] at gt
    by_contra! no
    exact gt.not_ge (by simpa only [mul_one] using Nat.mul_le_mul_left B no)
  have fb : 2^f≤B := by rw [he];exact Nat.le_mul_of_pos_right _ odd.pos
  have fp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((fb.trans gt.le).trans cap)
  refine ⟨x,f,big,fp,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^f)
    rw [←pow_add,Nat.add_sub_of_le fp]
    rw [hx] at cap
    exact (Nat.mul_le_mul_right x fb).trans cap
  by_cases ft : f≤t
  · rw [hx,he,mul_comm d, mul_assoc, mul_assoc, ←Nat.add_sub_of_le ft,pow_add] at res
    have cut := Nat.ModEq.mul_left_cancel' (by positivity : 2^f≠0) res
    exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr odd).pow_left _) cut
  simp [Nat.sub_eq_zero_of_le (by omega : t≤f),Nat.ModEq,Nat.mod_one]

theorem igf_step (fp : f≤p)
    (old : 2*u^2+u*min (4*(t-f)) u+12*u*r<(3*e+u)*g+4*u*((2*N+1)*(p-f))) :
    2*u^2+u*min (4*t) u+12*u*r<(3*e+u)*g+4*u*((2*N+1)*p) := by
  have cut : min (4*t) u≤min (4*(t-f)) u+4*f := by omega
  have cmp := Nat.mul_le_mul_left u cut
  have extra := Nat.le_mul_of_pos_left (u*f) (by omega : 0<2*N+1)
  have eq := congrArg (fun n => 4*u*((2*N+1)*n)) (Nat.sub_add_cancel fp)
  linarith only [old,cmp,eq,extra]

theorem igf_weighted {P Q : ℕ} (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (large : 2*g<u) (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1))
    (np : N=bayWidth d/u+1) (bp : 0<B) (gt : B<z) (cap : z≤2^p)
    (res : d*B ≡ z [MOD 2^t]) :
    2*u^2+u*min (4*t) u+12*u*r<(3*e+u)*g+4*u*((2*N+1)*p) := by
  by_cases dv : B∣z
  · obtain ⟨x,f,big,fp,lim,hit⟩ := igf_reduce bp gt cap res dv
    exact igf_step fp (hp_weighted bad H large weight qp saving np big lim hit)
  exact fr_fraction bad H large weight qp saving np bp gt cap res dv

theorem igf_suffix {P Q : ℕ} (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g k q)
    (large : 2*g<u) (weight : MuWeight P Q q k g) (qp : 0<Q)
    (saving : 2^r*Q^(bayWidth d/u-1)≤P^(bayWidth d/u-1))
    (np : N=bayWidth d/u+1) (cap : d%2^t≤2^p) :
    2*u^2+u*min (4*t) u+12*u*r<(3*e+u)*g+4*u*((2*N+1)*p) := by
  by_cases gt : 1<d%2^t
  · exact hp_weighted bad H large weight qp saving np gt cap (Nat.mod_modEq d _).symm
  have le : t≤padicValNat 2 (d-1) := by
    by_cases tp : t=0
    · omega
    have nz : d%2^t≠0 := by
      intro zero
      have dv := (dvd_pow_self 2 tp).trans (Nat.dvd_of_mod_eq_zero zero)
      have := H.eight
      omega
    apply (dog_order_iff H.lower.big t).mp
    have md := (Nat.mod_modEq d (2^t)).symm
    rw [show d%2^t=1 by omega] at md
    exact md
  have prior := za_combined bad H large weight qp saving
  have cmp := Nat.mul_le_mul_left u (show min (4*t) u≤4*padicValNat 2 (d-1) by omega)
  linarith only [prior,cmp,Nat.zero_le (4*u*((2*N+1)*p))]

theorem igf_positive (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (large : 2*g<u)
    (bp : 0<B) (gt : B<z) (cap : z≤2^p) (res : d*B ≡ z [MOD 2^t]) :
    2*u^2+u*min (4*t) u<(3*e+u)*g+4*u*((2*(bayWidth d/u+1)+1)*p) := by
  obtain ⟨_,k,q,H,_⟩ := mu_data bad dist gap large
  have out := igf_weighted (P:=1) (Q:=1) (r:=0) bad H large
    (.inl (by simpa using H.upper.le)) (by decide) (by simp) rfl bp gt cap res
  simpa using out

theorem igf_digits (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (gap : g=e+4-4*bayHeight d) (large : 2*g<u)
    (lim : (3*e+u)*g+4*u*((2*(bayWidth d/u+1)+1)*p)≤2*u^2+u*min (4*t) u) :
    2^p<d%2^t := by
  obtain ⟨_,k,q,H,_⟩ := mu_data bad dist gap large
  by_contra! cap
  have out := igf_suffix (P:=1) (Q:=1) (r:=0) bad H large
    (.inl (by simpa using H.upper.le)) (by decide) (by simp) rfl cap
  exact lim.not_gt (by simpa using out)

#print axioms igf_reduce
#print axioms igf_step
#print axioms igf_weighted
#print axioms igf_suffix
#print axioms igf_positive
#print axioms igf_digits

end FiveSeedForest
