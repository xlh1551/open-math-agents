import AnagallisBase

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {N d t : ℕ} {a c : ℤ}

-- The square of side floor(sqrt d)+1 contains two points of equal residue.
theorem ang_short (dp : 0<d) (t : ℕ) :
    ∃ a c : ℤ, (a,c)∈angBox d ∧ (a≠0 ∨ c≠0) ∧ (d:ℤ)∣a-(t:ℤ)*c := by
  let : NeZero d := ⟨dp.ne'⟩
  let f := fun z : ℕ×ℕ => (z.1:ZMod d)-(t:ZMod d)*z.2
  have card : (univ : Finset (ZMod d)).card < (alnBox (d.sqrt+1)).card := by
    rw [card_univ,ZMod.card,alnBox,card_product,card_range,←pow_two]
    exact Nat.lt_succ_sqrt' d
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card
    (f:=f) (fun _ _ => mem_univ _)
  simp only [alnBox,mem_product,mem_range] at hx hy
  refine ⟨(x.1:ℤ)-y.1,(x.2:ℤ)-y.2,?_,?_,?_⟩
  · simp only [angBox,mem_product,mem_Icc]
    omega
  · by_contra! bad
    exact ne (Prod.ext (by omega) (by omega))
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    unfold f at eq
    linear_combination eq

theorem ang_norm_div (ht : t∈angRoots d) (line : (d:ℤ)∣a-(t:ℤ)*c) :
    (d:ℤ)∣a^2+a*c+c^2 := by
  have root : d∣t^2+t+1 := Nat.modEq_zero_iff_dvd.mp (mem_filter.mp ht).2
  have cast : (d:ℤ)∣(t:ℤ)^2+t+1 := by exact_mod_cast root
  rw [show a^2+a*c+c^2=(a-(t:ℤ)*c)*(a+t*c+c)+((t:ℤ)^2+t+1)*c^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left line _) (dvd_mul_of_dvd_left cast _)

theorem ang_norm_bounds (box : (a,c)∈angBox d) (nz : a≠0 ∨ c≠0) :
    0<a^2+a*c+c^2 ∧ a^2+a*c+c^2≤3*(d:ℤ) := by
  simp only [angBox,mem_product,mem_Icc] at box
  obtain ⟨⟨al,au⟩,⟨cl,cu⟩⟩ := box
  have sa := mul_nonneg (show 0≤(d.sqrt:ℤ)+a by omega) (sub_nonneg.mpr au)
  have sc := mul_nonneg (show 0≤(d.sqrt:ℤ)+c by omega) (sub_nonneg.mpr cu)
  have sq : (d.sqrt:ℤ)^2≤d := by exact_mod_cast Nat.sqrt_le' d
  constructor
  · rcases nz with an|cn
    · nlinarith only [sq_pos_of_ne_zero an,sq_nonneg c,sq_nonneg (a+c)]
    · nlinarith only [sq_pos_of_ne_zero cn,sq_nonneg a,sq_nonneg (a+c)]
  · nlinarith only [sa,sc,sq,sq_nonneg (a-c)]

theorem ang_encode (hd : d∈angGood N) (ht : t∈angRoots d) :
    ∃ w∈angBox N,AngCode d t w.1 w.2 := by
  obtain ⟨dp,dn,_⟩ := ang_good hd
  obtain ⟨a,c,box,nz,line⟩ := ang_short dp t
  refine ⟨(a,c),?_,line,?_⟩
  · have := Nat.sqrt_le_sqrt dn
    simp only [angBox,mem_product,mem_Icc] at box ⊢
    omega
  · obtain ⟨k,eq⟩ := ang_norm_div ht line
    obtain ⟨lo,hi⟩ := ang_norm_bounds box nz
    have dd : (0:ℤ)<d := by exact_mod_cast dp
    rw [eq] at lo hi
    have kp : 0<k := pos_of_mul_pos_right lo dd.le
    have ku : k≤3 := le_of_mul_le_mul_left (hi.trans_eq (mul_comm _ _)) dd
    refine ⟨k.toNat,by omega,by omega,?_⟩
    change a^2+a*c+c^2=(k.toNat:ℤ)*d
    rw [Int.toNat_of_nonneg kp.le,eq,mul_comm]

#print axioms ang_short
#print axioms ang_norm_div
#print axioms ang_norm_bounds
#print axioms ang_encode

end FiveSeedForest
