import FiveBinarySparseWindow
namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog Finset
set_option maxHeartbeats 3000000

theorem price_abundance {n d B N : ℕ} {S : Finset ℕ} (D : Data n S)
    (ids : d∣padicValNat 2 n) (gt : 1<d) (far : 64*B≤2^N) (clear : separatedIndices d N)
    (low : oddPrice S (blockForest n S d)≤B) :
    1+1/(10*(B:ℚ))≤abundance (blockForest n S d) := by
  classical
  let T:=blockForest n S d
  let P:=oddPrice S T
  let k:=d.totient
  let F:=FermatSquarefree.block d
  let j:=charge T 2
  have dv:=(FermatSquarefree.block_dvd (by omega : 0<d)).trans (binary_lift D ids)
  have ⟨pay,_,prime⟩:=price_facts D ids gt
  have pp : 0<P := prod_pos (fun s sm => pow_pos ((D.repeated s).mp sm).1.pos _)
  have bp : 0<B := pp.trans_le low
  have bq : (0:ℚ)<B := by exact_mod_cast bp
  have res:=D.residue
  have od:=(Nat.odd_iff.mpr (by omega : padicValNat 2 n%2=1)).of_dvd_nat ids
  obtain ⟨C,cm,l,h⟩:=separated_window od bp far clear
  obtain ⟨u,v,u0,u3,v0,v3,cv⟩ : ∃u v : ℕ,0<u ∧ u≤3 ∧ 0<v ∧ v≤3 ∧ C=(u:ℚ)/v := by
    simp only [centers,mem_insert,mem_singleton] at cm
    rcases cm with rfl|rfl|rfl
    · exact ⟨1,1,by decide,by decide,by decide,by decide,by norm_num⟩
    · exact ⟨3,2,by decide,by decide,by decide,by decide,by norm_num⟩
    · exact ⟨2,3,by decide,by decide,by decide,by decide,by norm_num⟩
  have kp : (0:ℚ)<2^k := by positivity
  have vq : (0:ℚ)<v := by exact_mod_cast v0
  have uq : (0:ℚ)<u := by exact_mod_cast u0
  change (1-1/(16*(B:ℚ)))*C≤(F:ℚ)/2^k at l
  change (F:ℚ)/2^k≤(1+1/(24*(B:ℚ)))*C at h
  rw [cv] at l h
  have lq := mul_le_mul_of_nonneg_left ((le_div_iff₀ kp).mp l) vq.le
  have hq := mul_le_mul_of_nonneg_left ((div_le_iff₀ kp).mp h) vq.le
  field_simp [vq.ne'] at lq hq
  have lb : (1-1/(16*(B:ℚ)))*u*2^k≤v*F := by
    field_simp [bq]
    nlinarith only [lq]
  have ub : (v:ℚ)*F≤(1+1/(24*(B:ℚ)))*(u*2^k) := by
    field_simp [bq]
    nlinarith only [hq]
  have pq:=(payment_interval D dv).1
  change F≤payment S T at pq
  rw [pay,Nat.mul_comm] at pq
  have rr : (F:ℚ)≤P*2^j := by exact_mod_cast pq
  have hl:=mul_le_mul_of_nonneg_left rr vq.le
  have dist:=isolated_price low prime pp u0 u3 v0 v3 (lb.trans (by simpa only [mul_assoc] using hl))
  have bal:=payment_scaled D dv
  change (payment S T:ℚ)=(F:ℚ)*abundance T at bal
  rw [pay,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at bal
  have eq : (v:ℚ)*P*2^j=v*F*abundance T := by linear_combination (v:ℚ)*bal
  rw [eq] at dist
  let z:ℚ:=1/B
  have zp : 0<z := by dsimp [z];positivity
  have z1 : z≤1 := (div_le_one bq).mpr (by exact_mod_cast bp)
  have zz:=mul_le_mul_of_nonneg_left z1 zp.le
  have cross : (1+1/(10*(B:ℚ)))*(1+1/(24*(B:ℚ)))≤1+1/(6*(B:ℚ)) := by
    have a : 1/(10*(B:ℚ))=z/10 := by dsimp [z];ring
    have b : 1/(24*(B:ℚ))=z/24 := by dsimp [z];ring
    have c : 1/(6*(B:ℚ))=z/6 := by dsimp [z];ring
    rw [a,b,c];nlinarith only [zz,zp]
  by_contra! insufficient
  change abundance T<_ at insufficient
  have aq : 0≤abundance T := prod_nonneg (fun _ _ => by positivity)
  have total:=mul_le_mul_of_nonneg_right ub aq
  have strict:=mul_lt_mul_of_pos_left insufficient (show 0<(1+1/(24*(B:ℚ)))*(u*2^k) by positivity)
  have up:=mul_le_mul_of_nonneg_right cross (show 0≤(u:ℚ)*2^k by positivity)
  nlinarith only [total,strict,up,dist]

theorem capped_price_count {n N B : ℕ} {S J : Finset ℕ} (D : Data n S) (bp : 0<B)
    (ids : ∀d∈J,d∣padicValNat 2 n) (gt : ∀d∈J,1<d) (far : 64*B≤2^N)
    (clear : ∀d∈J,separatedIndices d N) (low : ∀d∈J,oddPrice S (blockForest n S d)≤B) :
    J.card<5*B := by
  have bq : (0:ℚ)<B := by exact_mod_cast bp
  have weighted : (1+1/(10*(B:ℚ)))^J.card≤∏d∈J,abundance (blockForest n S d) := by
    rw [←prod_const]
    exact prod_le_prod (fun _ _ => by positivity) (fun d m => price_abundance D (ids d m) (gt d m) far (clear d m) (low d m))
  have cap:=weighted.trans_lt (proper_forest_product D ids gt)
  have bern (m : ℕ) : 1+(m:ℚ)*(1/(10*(B:ℚ)))≤(1+1/(10*(B:ℚ)))^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ,Nat.cast_succ]
      have step:=mul_le_mul_of_nonneg_right ih (show 0≤1+1/(10*(B:ℚ)) by positivity)
      nlinarith only [step,mul_nonneg (show 0≤(m:ℚ) by positivity) (sq_nonneg (1/(10*(B:ℚ))))]
  have result:=(bern J.card).trans_lt cap
  field_simp [bq] at result
  exact_mod_cast (show (J.card:ℚ)<5*B by linarith)
end FiveSeedForest
#print axioms FiveSeedForest.price_abundance
#print axioms FiveSeedForest.capped_price_count
