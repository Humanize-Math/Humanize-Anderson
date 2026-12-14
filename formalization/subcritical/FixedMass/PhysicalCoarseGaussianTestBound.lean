import FixedMass.PhysicalCoarseGaussianBranch

/-! Uniform diagonal bound for the translated heat-pair tests in the
raw Gaussian branch of the v9 linear estimate. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_coarsePeriodic_heatPair_diagonal_sq_gaussian_le {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L s t : ℝ} [Fact (0 < L)], 2*Real.sqrt T ≤ L →
      s ∈ Icc τ T → t ∈ Icc τ T → ∀ x y : PAMTorus L,
      (∫ z, (compactTorusHeat4 L s (z-x)*compactTorusHeat4 L t (z-y))^2) ≤
        B*Real.exp (-(dist x y)^2/(16*T)) := by
  obtain ⟨A,hA,hHeat⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window hτ hT
  let F (z : Coordinates 4) := Real.exp (-(‖z‖^2/(8*T)))
  have hFI : Integrable F := by
    have h := integrable_coarseGaussian_sup_norm (show 0 < 1/(8*T) by positivity)
    refine h.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [F]
    congr 2
    ring
  let C := ∫ z, F z
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ Real.exp_nonneg _
  refine ⟨A^4*C,by positivity,?_⟩
  intro L s t _ hL hs ht x y
  let G (z : PAMTorus L) := Real.exp (-(‖z‖^2/(8*T)))
  have hN : Continuous (fun z : PAMTorus L ↦ ‖z‖) := continuous_norm
  have hGC : Continuous G := Real.continuous_exp.comp ((hN.pow 2).div_const (8*T)).neg
  have hGI : Integrable G := hGC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG : (∫ z, G z) ≤ C := by
    have hMap : (∫ z, G z ∂Measure.map (torusProjection4 L) ((volume : Measure (Coordinates 4)).restrict
        (centeredCoarsePeriodCell L))) = ∫ z in centeredCoarsePeriodCell L, G (torusProjection4 L z) :=
      integral_map (measurePreserving_torusProjection4_centered L).aemeasurable (by
        rw [(measurePreserving_torusProjection4_centered L).map_eq]
        exact hGI.aestronglyMeasurable)
    rw [(measurePreserving_torusProjection4_centered L).map_eq] at hMap
    rw [hMap]
    have he : (fun z ↦ G (torusProjection4 L z)) =ᵐ[(volume : Measure (Coordinates 4)).restrict
        (centeredCoarsePeriodCell L)] F := by
      filter_upwards [ae_restrict_mem (measurableSet_centeredCoarsePeriodCell L)] with z hz
      rw [show G (torusProjection4 L z) = Real.exp (-(‖torusProjection4 L z‖^2/(8*T))) from rfl,
        coarseProjection_norm_eq L z hz]
    rw [integral_congr_ae he]
    exact setIntegral_le_integral hFI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have hShift : (∫ z, G (z-x)) = ∫ z, G z := by
    rw [show (fun z ↦ G (z-x)) = fun z ↦ G ((MeasurableEquiv.addRight (-x)) z) by
      funext z; congr 1; exact sub_eq_add_neg z x]
    exact MeasurePreserving.integral_comp' (f := MeasurableEquiv.addRight (-x))
      (measurePreserving_add_right (volume : Measure (PAMTorus L)) (-x)) G
  have hGI' : Integrable (fun z ↦ G (z-x)) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      ((measurePreserving_add_right (volume : Measure (PAMTorus L)) (-x)).integrable_comp
        hGI.aestronglyMeasurable).2 hGI
  let H (z : PAMTorus L) := (compactTorusHeat4 L s (z-x)*compactTorusHeat4 L t (z-y))^2
  have hH : Integrable H :=
    (((uvCompactTorusHeat4_continuous (hτ.trans_le hs.1)).comp (continuous_id.sub continuous_const)).mul
      ((uvCompactTorusHeat4_continuous (hτ.trans_le ht.1)).comp (continuous_id.sub continuous_const))).pow 2
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let c := A^4*Real.exp (-(dist x y)^2/(16*T))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hDom (z : PAMTorus L) : H z ≤ c*G (z-x) := by
    let a := ‖z-x‖
    let b := ‖z-y‖
    have hxa := hHeat hL hs (z-x)
    have hyb := hHeat hL ht (z-y)
    have hTri : dist x y ≤ a+b := by
      have h := dist_triangle x z y
      simpa only [a,b,← dist_eq_norm,dist_comm x z] using h
    have hSq : (dist x y)^2 ≤ 2*(a^2+b^2) := by
      have h := pow_le_pow_left₀ dist_nonneg hTri 2
      nlinarith only [h,sq_nonneg (a-b)]
    have hExp : Real.exp (-(a^2/(8*T)))^2 * Real.exp (-(b^2/(8*T)))^2 ≤
        Real.exp (-(dist x y)^2/(16*T)) * Real.exp (-(a^2/(8*T))) := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hDiv : (dist x y)^2/(16*T) ≤ (a^2+b^2)/(8*T) := by
        apply (div_le_div_iff₀ (by positivity : 0 < 16*T) (by positivity : 0 < 8*T)).2
        nlinarith only [mul_le_mul_of_nonneg_right hSq hT.le]
      rw [add_div] at hDiv
      have hN : 0 ≤ b^2/(8*T) := by positivity
      rw [neg_div]
      push_cast
      linarith only [hDiv,hN]
    have hA₁ : 0 ≤ compactTorusHeat4 L s (z-x) := periodHeat4Real_nonneg _ _ _
    have hA₂ : 0 ≤ compactTorusHeat4 L t (z-y) := periodHeat4Real_nonneg _ _ _
    have hE := pow_le_pow_left₀ (mul_nonneg hA₁ hA₂)
      (mul_le_mul hxa hyb hA₂ (by positivity)) 2
    change (compactTorusHeat4 L s (z-x)*compactTorusHeat4 L t (z-y))^2 ≤ _
    refine hE.trans ?_
    change (A*Real.exp (-(a^2/(8*T)))*(A*Real.exp (-(b^2/(8*T)))))^2 ≤ _
    rw [show (A*Real.exp (-(a^2/(8*T)))*(A*Real.exp (-(b^2/(8*T)))))^2 =
      A^4*(Real.exp (-(a^2/(8*T)))^2*Real.exp (-(b^2/(8*T)))^2) by ring]
    exact (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by dsimp only [c,G,a]; ring)
  calc
    _ ≤ ∫ z, c*G (z-x) := integral_mono hH (hGI'.const_mul c) hDom
    _ = c*(∫ z, G z) := by rw [integral_const_mul,hShift]
    _ ≤ c*C := mul_le_mul_of_nonneg_left hG hc
    _ = _ := by dsimp only [c]; ring

set_option maxHeartbeats 850000 in
theorem exists_coarsePeriodic_weightedHeatPair_diagonal_sq_le {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L s t : ℝ} [Fact (0 < L)], 2*Real.sqrt T ≤ L →
      s ∈ Icc τ T → t ∈ Icc τ T → ∀ x y : PAMTorus L,
      (1+dist x y)^32 * (∫ z, (compactTorusHeat4 L s (z-x)*compactTorusHeat4 L t (z-y))^2) ≤ B := by
  obtain ⟨A,hA,hHeat⟩ := exists_coarsePeriodic_heatPair_diagonal_sq_gaussian_le hτ hT
  obtain ⟨C,hC,hExp⟩ := exists_coarseGaussian_le_polynomial (show 0 < 3*T by positivity)
  refine ⟨A*(2:ℝ)^16*C^3,by positivity,?_⟩
  intro L s t _ hL hs ht x y
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  have hD₁ : 1 ≤ 1+d^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hP : (1+d)^32 ≤ (2:ℝ)^16*(1+d^2)^18 := by
    rw [show (32 : ℕ) = 2*16 by decide,pow_mul]
    have h : (1+d)^2 ≤ 2*(1+d^2) := by nlinarith only [sq_nonneg (d-1)]
    refine (pow_le_pow_left₀ (sq_nonneg _) h 16).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD₁ (by decide)) (by positivity)
  have hGauss : Real.exp (-d^2/(16*T)) ≤ C^3*((1+d^2)^18)⁻¹ := by
    have h := pow_le_pow_left₀ (Real.exp_nonneg _) (hExp d) 3
    rw [← Real.exp_nat_mul,mul_pow,inv_pow,← pow_mul] at h
    exact (show Real.exp (-d^2/(16*T)) = Real.exp ((3:ℕ)*(-(d^2/(16*(3*T))))) by
      congr 1
      push_cast
      field_simp [hT.ne']
      ring).trans_le h
  have hW : (1+d)^32*Real.exp (-d^2/(16*T)) ≤ (2:ℝ)^16*C^3 := by
    exact (mul_le_mul hP hGauss (Real.exp_nonneg _) (by positivity)).trans_eq (by field_simp [show 1+d^2 ≠ 0 by positivity]; ring)
  exact (mul_le_mul_of_nonneg_left (hHeat hL hs ht x y) (by positivity)).trans
    ((show (1+d)^32*(A*Real.exp (-(d^2)/(16*T))) = A*((1+d)^32*Real.exp (-d^2/(16*T))) by ring_nf).trans_le
      ((mul_le_mul_of_nonneg_left hW hA).trans_eq (by ring)))

def coarsePeriodicGaussianTest {L t : ℝ} [Fact (0 < L)] (ht : 0 < t) (x : PAMTorus L) :
    C(PAMTorus L, ℝ) :=
  ⟨fun y ↦ compactTorusHeat4 L t (y-x),(uvCompactTorusHeat4_continuous ht).comp (continuous_id.sub continuous_const)⟩

set_option maxHeartbeats 1300000 in
theorem exists_normalized_microscopicGaussianPairing_weighted_heatPair_log_mgf_le
    {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r ε z s t : ℝ} [Fact (0 < (1 : ℝ)/r)], 0 < r → 2*Real.sqrt T ≤ 1/r →
      0 < ε → ε < 1 → 0 < z → ∀ (hs : s ∈ Icc τ T) (ht : t ∈ Icc τ T)
      (θ strength : ℝ) (x y : PAMTorus (1/r)),
      let a (_ : Fin 1) := (1+dist x y)^16
      let f (_ : Fin 1) := coarsePeriodicGaussianTest (hτ.trans_le hs.1) x
      let k (_ : Fin 1) := coarsePeriodicGaussianTest (hτ.trans_le ht.1) y
      let ψ := diagonalTensorTest (fun j ↦ r⁻¹^2*a j)
        (fun j ↦ unitCoarseDilatedTest (f j)) (fun j ↦ unitCoarseDilatedTest (k j))
      let Z := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
      let L := logCutoff ε
      Real.log (mgf Z P (θ*L*z)) / (L*z^2) ≤ θ^2/2*strength^2*B := by
  obtain ⟨B,hB,hW⟩ := exists_coarsePeriodic_weightedHeatPair_diagonal_sq_le hτ hT
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ φ W r ε z s t _ hr hL hε hε₁ hz hs ht θ strength x y a f k ψ Z L
  have h := normalized_microscopicGaussianPairing_dilated_tensor_log_mgf_le φ W hr hε hε₁ hz θ strength a f k
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [Fin.sum_univ_one,a,f,k,coarsePeriodicGaussianTest,ContinuousMap.coe_mk]
  have hEq (u : PAMTorus (1/r)) :
      ((1+dist x y)^16*compactTorusHeat4 (1/r) s (u-x)*compactTorusHeat4 (1/r) t (u-y))^2 =
        (1+dist x y)^32*(compactTorusHeat4 (1/r) s (u-x)*compactTorusHeat4 (1/r) t (u-y))^2 := by
    rw [mul_pow,mul_pow,← pow_mul]
    norm_num <;> ring
  simp_rw [hEq]
  rw [integral_const_mul]
  exact hW hL hs ht x y

end FixedMass
