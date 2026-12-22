import AspenArithmetic

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {A B M n k d v s e m p q c b h x i j t l r a w f u y z : ℕ}


theorem hazel_binomial (x n : ℕ) :
    ∃y : ℕ,(1+x)^n=1+n*x+x^2*y := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨n+(1+x)*y,by rw [pow_succ,hy];ring⟩

theorem hazel_rise (start : 3≤h) (base : 2^r=1+q^h*t) (le : h≤m) :
    ∃v z : ℕ,2^v=1+q^m*(t+q^2*z) := by
  induction m,le using Nat.le_induction with
  | base => exact ⟨r,0,by simpa using base⟩
  | succ m hm ih =>
    obtain ⟨v,z,eq⟩ := ih
    let x := t+q^2*z
    obtain ⟨y,bm⟩ := hazel_binomial (q^m*x) q
    refine ⟨v*q,z+q^(m-3)*x^2*y,?_⟩
    have factors : q^m*q^m=q^(m+1)*q^2*q^(m-3) := by
      rw [←pow_add,←pow_add,←pow_add,show m+m=m+1+2+(m-3) by omega]
    rw [pow_mul,eq,show t+q^2*z=x from rfl,bm,mul_pow,sq (q^m),factors]
    rw [pow_succ q m]
    unfold x
    ring

theorem hazel_prime (big : 1<q) (nd : ¬q∣t) :
    ∃p g v z : ℕ,p.Prime ∧ q=g*(p*v) ∧ t=g*z ∧ ¬p∣z := by
  let g := q.gcd t
  have gp : 0<g := Nat.gcd_pos_of_pos_left t (by omega : 0<q)
  have qg : q=g*(q/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q t)).symm
  have tg : t=g*(t/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q t)).symm
  have ne : q/g≠1 := by
    intro one
    rw [one,mul_one] at qg
    apply nd
    rw [qg];exact Nat.gcd_dvd_right q t
  obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd ne
  have cop : Nat.Coprime (q/g) (t/g) := Nat.coprime_div_gcd_div_gcd gp
  obtain ⟨v,hv⟩ := dv
  refine ⟨p,g,v,t/g,pp,by rw [←hv];exact qg,tg,?_⟩
  intro hit
  exact pp.not_dvd_one (by rw [←cop.gcd_eq_one];exact Nat.dvd_gcd ⟨v,hv⟩ hit)

theorem hazel_linear (sq : n∣x^2) (i : ℕ) :
    (1+x)^i ≡ 1+i*x [MOD n] := by
  obtain ⟨y,hy⟩ := hazel_binomial x i
  rw [hy]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left sq _)

theorem hazel_stride (start : 3≤h) (base : 2^r=1+q^h*t)
    (fac : q=b*(p*v)) (co : t=b*z) (le : h≤m) :
    ∃s w : ℕ,q^(m+2)=w*p^2 ∧ p^2∣w ∧ 2^s ≡ 1+w*z [MOD q^(m+2)] := by
  obtain ⟨i,y,eq⟩ := hazel_rise start base le
  let l := b*v
  have ql : q=l*p := by unfold l;rw [fac];ring
  refine ⟨i*(v*l),q^m*l^2,?_,?_,?_⟩
  · rw [pow_add,mul_assoc (q^m) (l^2),←mul_pow,←ql]
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow p (show 2≤m by omega)).trans
      (pow_dvd_pow_of_dvd (show p∣q by rw [ql];exact dvd_mul_left _ _) m)) _
  have sq : q^(m+2)∣(q^m*(t+q^2*y))^2 := by
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [pow_mul,eq]
  refine (hazel_linear sq (v*l)).trans ?_
  have id : 1+v*l*(q^m*(t+q^2*y))=1+q^m*l^2*z+q^(m+2)*(v*l*y) := by
    rw [co,pow_add];unfold l;ring
  rw [id]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)

theorem hazel_target (pp : p.Prime) (odd : p≠2) (np : 0<n) (eq : n=w*p^2)
    (dv : p^2∣w) (good : ¬p∣z) :
    ∃x t : ℕ,z+n=x+w*t ∧ 2*n<8*x ∧ 8*x<3*n ∧ ¬p∣x := by
  have wp : 0<w := by by_contra! no;rw [show w=0 by omega,zero_mul] at eq;omega
  have hp : 9≤p^2 := Nat.pow_le_pow_left (by have := pp.two_le;omega : 3≤p) 2
  have margin : 8*w<n := by nlinarith [Nat.mul_le_mul_left w hp]
  let b := n/4+1
  let u := z+n-b
  have base : b≤z+n := by unfold b;omega
  have link : z+n=b+u%w+w*(u/w) := by
    rw [add_assoc,Nat.mod_add_div]
    exact (Nat.add_sub_of_le base).symm
  have lo := Nat.mod_lt u wp
  refine ⟨b+u%w,u/w,link,by unfold b;omega,by unfold b;omega,?_⟩
  intro hit
  have pw := (dvd_pow_self p (by decide : 2≠0)).trans dv
  have pn : p∣n := by rw [eq];exact dvd_mul_of_dvd_left pw _
  exact good ((Nat.dvd_add_iff_left pn).mpr (by
    rw [link];exact Nat.dvd_add hit (dvd_mul_of_dvd_left pw _)))

theorem hazel_orbit (pp : p.Prime) (odd : p≠2) (np : 0<n) (eq : n=w*p^2)
    (dv : p^2∣w) (unit : ¬p∣y) (stride : 2^s ≡ 1+w*y [MOD n]) (good : ¬p∣z) :
    ∃i x : ℕ,i<p^2 ∧ 2*n<8*x ∧ 8*x<3*n ∧ 2^(s*i)*x ≡ z [MOD n] := by
  obtain ⟨x,t,link,lo,hi,xp⟩ := hazel_target pp odd np eq dv good
  have co : Nat.Coprime (x*y) (p^2) := (pp.coprime_iff_not_dvd.mpr
    (fun h => (pp.dvd_mul.mp h).elim xp unit)).symm.pow_right _
  obtain ⟨i,il,rem⟩ := Nat.exists_mul_mod_eq_of_coprime t co (by have := pp.pos;positivity)
  have lin : x*y*i ≡ t [MOD p^2] := rem
  have hit := lin.mul_left' w
  rw [←eq] at hit
  have sq : n∣(w*y)^2 := by
    rw [eq,mul_pow,sq w]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ dv) _
  refine ⟨i,x,il,lo,hi,?_⟩
  rw [pow_mul]
  calc
    _ ≡ (1+i*(w*y))*x [MOD n] := ((stride.pow i).trans (hazel_linear sq i)).mul_right _
    _ = x+w*(x*y*i) := by ring
    _ ≡ x+w*t [MOD n] := hit.add_left _
    _ = z+n := link.symm
    _ ≡ z [MOD n] := Nat.add_modEq_left_iff.mpr (dvd_refl _)

theorem hazel_remainder (np : 0<n) (hit : n*f ≡ x [MOD 2^l]) (low : x<2^l) :
    ∃z : ℕ,z<n ∧ n*(f%2^l)=x+2^l*z := by
  have rem : n*(f%2^l)%2^l=x := by
    rw [Nat.mul_mod_mod]
    exact Eq.trans hit (Nat.mod_eq_of_lt low)
  have link := Nat.mod_add_div (n*(f%2^l)) (2^l)
  rw [rem] at link
  have high := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt f (show 0<2^l by positivity))
    np
  rw [mul_comm n (2^l)] at high
  exact ⟨_,Nat.lt_of_mul_lt_mul_left (show 2^l*(n*(f%2^l)/2^l)<2^l*n by omega),link.symm⟩

theorem hazel_shift (odd : Odd n) (start : n*(f%2^l)=x+2^l*z)
    (next : n*(f%2^(l+s))=x+2^(l+s)*y) (yn : y<n)
    (hit : 2^s*b ≡ z [MOD n]) (bn : b<n) : b=y := by
  have first : x+2^l*z ≡ 0 [MOD n] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [←start];exact dvd_mul_right _ _)
  have second : x+2^(l+s)*y ≡ 0 [MOD n] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [←next];exact dvd_mul_right _ _)
  have step := Nat.ModEq.add_left_cancel' x (first.trans second.symm)
  rw [pow_add,mul_assoc] at step
  have cop := (Nat.coprime_two_right.mpr odd)
  have more := Nat.ModEq.cancel_left_of_coprime (cop.pow_right l) step
  exact (Nat.ModEq.cancel_left_of_coprime (cop.pow_right s) (hit.trans more)).eq_of_lt_of_lt bn yn

theorem hazel_interval (np : 0<n) (link : n*b=x+2^l*z)
    (lo : 2*n<8*z) (hi : 8*z<3*n) (cap : 8*x<2^l) (le : 3≤l) :
    2*2^(l-3)≤b ∧ b<3*2^(l-3) := by
  have eq : 2^l=8*2^(l-3) := by rw [show 8=2^3 by decide,←pow_add,Nat.add_sub_of_le le]
  rw [eq] at link cap
  have lp : 0<2^(l-3) := by positivity
  constructor
  · apply Nat.le_of_mul_le_mul_left _ np
    nlinarith only [link,Nat.mul_le_mul_right (2^(l-3)) lo.le,Nat.zero_le x]
  apply Nat.lt_of_mul_lt_mul_left (show n*b<n*(3*2^(l-3)) from ?_)
  nlinarith only [link,cap,Nat.mul_le_mul_right (2^(l-3)) (show 8*z+1≤3*n by omega)]

theorem hazel_unit (pp : p.Prime) (ne : p≠2) (dv : p∣q) (good : ¬p∣alderCatalan j)
    (u : ℕ) : ¬p∣alderPoly (q^2) (2^u) (j+1) := by
  rw [alder_step]
  have first := dvd_mul_of_dvd_left (dv.trans (dvd_pow_self q (by decide : 2≠0))) (alderPoly (q^2) (2^u) j)
  intro hit
  have last := (pp.dvd_mul.mp ((Nat.dvd_add_iff_right first).mpr hit)).resolve_left good
  exact ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
    (pp.dvd_of_dvd_pow (pp.dvd_of_dvd_pow last)))

theorem hazel_size (scale : q^2≤2^u) (j : ℕ) :
    8*alderPoly (q^2) (2^u) (j+1)<2^(j*u+(2*j+5)) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 8 (alder_major scale j))
  have eq : 2^(j*u+(2*j+5))=32*4^j*(2^u)^j := by
    rw [mul_comm j u,pow_add,pow_add 2 (2*j) 5,pow_mul,pow_mul]
    ring
  rw [eq]
  have pos : 0<4^j*(2^u)^j := by positivity
  nlinarith

theorem hazel_block (pp : p.Prime) (ne : p≠2) (odd : Odd n) (np : 0<n)
    (eq : n=w*p^2) (dv : p^2∣w) (unit : ¬p∣y) (stride : 2^s ≡ 1+w*y [MOD n])
    (good : ¬p∣x) (cap : 8*x<2^l) (le : 3≤l)
    (all : ∀i : ℕ,i<p^2 → n*f ≡ x [MOD 2^(l+s*i)]) :
    ∃b v : ℕ,f ≡ b [MOD 8*2^v] ∧ 2*2^v≤b ∧ b<3*2^v := by
  have hit : n*f ≡ x [MOD 2^l] := by simpa using all 0 (by have := pp.pos;positivity)
  obtain ⟨z,_,link⟩ := hazel_remainder np hit (by omega)
  have pn : p∣n := by rw [eq];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have zgood : ¬p∣z := by
    intro zp
    have hd := dvd_mul_of_dvd_left pn (f%2^l)
    rw [link] at hd
    exact good ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right zp _)).mpr hd)
  obtain ⟨i,b,il,lo,hi,shift⟩ := hazel_orbit pp ne np eq dv unit stride zgood
  have high := cap.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right l (s*i)))
  obtain ⟨t,tn,next⟩ := hazel_remainder np (all i il) (by omega)
  have same := hazel_shift odd link next tn shift (by omega)
  subst t
  refine ⟨f%2^(l+s*i),l+s*i-3,?_,hazel_interval np next lo hi high (by omega)⟩
  rw [show 8=2^3 by decide,←pow_add,Nat.add_sub_of_le (by omega : 3≤l+s*i)]
  simp [Nat.ModEq]

theorem hazel_far (large : 4*k<x) (far : x≤2*y) : k*x<y^2 := by
  have pos : 0<x := by omega
  nlinarith only [Nat.mul_lt_mul_of_pos_right large pos,Nat.pow_le_pow_left far 2]

theorem hazel_close (near : x<2*d) (le : b≤x) (eq : y^2+b=d*q)
    (high : 2*k+2<q) : k*x<y^2 := by
  have pos : 0<d := by omega
  nlinarith only [Nat.mul_lt_mul_of_pos_left high pos,Nat.mul_le_mul_left k near.le,near,eq,le]

#print axioms hazel_binomial
#print axioms hazel_rise
#print axioms hazel_prime
#print axioms hazel_linear
#print axioms hazel_stride
#print axioms hazel_target
#print axioms hazel_orbit
#print axioms hazel_remainder
#print axioms hazel_shift
#print axioms hazel_interval
#print axioms hazel_unit
#print axioms hazel_size
#print axioms hazel_block
#print axioms hazel_far
#print axioms hazel_close

end FiveSeedForest
