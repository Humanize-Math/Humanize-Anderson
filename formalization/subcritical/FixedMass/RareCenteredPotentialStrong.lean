import FixedMass.RareCenteredPotentialKernel
import FixedMass.RareKernelStrongAction
import FixedMass.RareRealKernelOperator
import FixedMass.RareRoughProfileExponential
import FixedMass.RareRayleighDilationBall
import FixedMass.PhysicalRoughSchur

/-! The effective smoothed kernel of the actual physical sample
converges strongly after applying it to the convergent heat input. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareCenteredPotentialStrongUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem rareCenteredPotentialProjection_continuous (r : ℝ) :
    Continuous (rareRoughCellProjection r (0:UnitTorus)) := by
  have hP : Continuous (torusProjection4 1) := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  have h := hP.comp ((continuous_const : Continuous (fun _ : Coordinates 4 ↦ r)).smul
    (continuous_id : Continuous (id : Coordinates 4 → Coordinates 4)))
  unfold rareRoughCellProjection
  simpa only [zero_add,Function.comp_def,id_eq] using h

set_option maxHeartbeats 5700000 in
set_option maxRecDepth 3500 in
theorem exists_tendsto_rareCenteredSmoothedPotential_of_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {m δ α η : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hη : 0 < η) (L ρ : ℕ → ℝ)
    (hL₀ : ∀ n, Fact (0 < L n)) (hρ : ∀ n, 0 < ρ n)
    (hL : Tendsto L atTop atTop) (hRel : Tendsto (fun n ↦ ρ n/(L n)⁻¹) atTop (𝓝 η))
    (U : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ᶠ n in atTop, physicalScreeningGapAt m hm (hρ n) δ ((U n).operator (ω n)))
    (T : Coordinates 4 → Coordinates 4 → ℂ) :
    let r (n : ℕ) := (L n)⁻¹
    let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ((U n).operator (ω n))
    let ht (n : ℕ) := mul_pos hα (sq_pos_of_pos (hρ n))
    let X (n : ℕ) (x : Coordinates 4) := rareRoughCellProjection (r n) (0:UnitTorus) x
    (∀ x y, Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (ht n) (V n) (X n x,X n y))
      atTop (𝓝 (T x y))) →
    ∃ S : EuclideanRealL2 →L[ℝ] EuclideanRealL2,
      (∀ u : EuclideanRealL2, ⇑(S u) =ᵐ[volume] (fun x ↦ (∫ y,T x y*(u y:ℂ)).re)) ∧
      ∀ (u : ℕ → EuclideanRealL2) (v : EuclideanRealL2), Tendsto u atTop (𝓝 v) →
      Tendsto (fun n ↦ @rareCenteredRealize (L n) (hL₀ n)
        (@rareScaledSmoothedPotential (L n) m α ((ρ n)^2) (hL₀ n) hm hα.le (pow_pos (hρ n) 2)
          ((U n).operator (ω n))) (u n)) atTop (𝓝 (S v)) := by
  intro r V ht X hT
  let P (n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareScaledSmoothedPotential (L n) m α ((ρ n)^2) (hL₀ n) hm hα.le (pow_pos (hρ n) 2) ((U n).operator (ω n)))
  let K (n : ℕ) := @rareCenteredSmoothedPotentialKernel (L n) m α ((ρ n)^2) (hL₀ n) hm hα (pow_pos (hρ n) 2)
    ((U n).operator (ω n))
  let V₀ (z : Coordinates 4 × Coordinates 4) := T z.1 z.2
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (hL₀ n).out
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hxC (x : Coordinates 4) : ∀ᶠ n in atTop, x ∈ centeredFundamentalCell4 (L n) := by
    filter_upwards [(tendsto_atTop.1 hL) (2*‖x‖+1)] with n hn
    exact closedBall_subset_centeredFundamentalCell4 (R := ‖x‖) (by linarith only [hn])
      (by rw [Metric.mem_closedBall,dist_zero_right])
  have hLimit (x y : Coordinates 4) : Tendsto (fun n ↦ K n (x,y)) atTop (𝓝 (V₀ (x,y))) := by
    refine (hT x y).congr' ?_
    filter_upwards [hxC x,hxC y] with n hx hy
    dsimp only [K,rareCenteredSmoothedPotentialKernel]
    rw [if_pos ⟨hx,hy⟩]
    rfl
  have hMeas (n : ℕ) : Measurable (K n) := by
    have hc := centeredFundamentalCell4_measurable (L n)
    have hX := (rareCenteredPotentialProjection_continuous (r n)).measurable
    have hh := ((continuous_physicalHeatSmoothedKernel (ht n) (V n)).measurable.comp
      ((hX.comp measurable_fst).prodMk (hX.comp measurable_snd))).const_mul (((r n)^6:ℝ):ℂ)
    simpa only [K,rareCenteredSmoothedPotentialKernel] using hh.piecewise (hc.prod hc) measurable_const
  have hV₀ : Measurable V₀ := by
    apply measurable_of_tendsto_metrizable' (f := K) atTop hMeas
    rw [tendsto_pi_nhds]
    exact fun z ↦ hLimit z.1 z.2
  obtain ⟨C,γ,hC,hγ,hDecay⟩ := exists_rareRoughProfile_exponential_bound_of_scaled_limit hm hδ hα
  have hDecay' := hDecay hη r ρ hr hρ hr₀ hRel U ω hGap (fun _ ↦ (0:UnitTorus)) T hT
  obtain ⟨D,hD,hInt⟩ := exists_rareRoughProfile_exp_row_integral_le hγ
  let W (z : Coordinates 4 × Coordinates 4) :=
    C*η⁻¹^6*Real.exp (-(γ*(dist z.1 z.2/η)))
  let B := C*η⁻¹^6*D*η^4+1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hWm : Measurable W := by unfold W; fun_prop
  have hW (z : Coordinates 4 × Coordinates 4) : ‖V₀ z‖ ≤ W z := hDecay' z.1 z.2
  have hWb (z : Coordinates 4 × Coordinates 4) : W z ≤ C*η⁻¹^6 :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ.le (div_nonneg dist_nonneg hη.le))))
  have hRow (x : Coordinates 4) : (∫ y,W (x,y)) ≤ B := by
    change (∫ y,C*η⁻¹^6*Real.exp (-(γ*(dist x y/η)))) ≤ B
    rw [integral_const_mul]
    exact ((mul_le_mul_of_nonneg_left (hInt hη x).2 (by positivity)).trans_eq (mul_assoc _ _ _).symm).trans
      (le_add_of_nonneg_right zero_le_one)
  have hCol (y : Coordinates 4) : (∫ x,W (x,y)) ≤ B := by simpa only [W,dist_comm] using hRow y
  have hRowI (x : Coordinates 4) : Integrable (fun y ↦ W (x,y)) := ((hInt hη x).1.const_mul _)
  have hColI (y : Coordinates 4) : Integrable (fun x ↦ W (x,y)) := by simpa only [W,dist_comm] using hRowI y
  obtain ⟨S,hS,hS'⟩ := exists_rareRealKernelOperator_of_schur hV₀ hWm hW hWb hB hRowI
    (.of_forall hColI) hRow (.of_forall hCol)
  refine ⟨S,hS',?_⟩
  have hP (n : ℕ) (u : EuclideanRealL2) : ⇑(P n u) =ᵐ[volume]
      (fun x ↦ (∫ y,K n (x,y)*(u y:ℂ)).re) := by
    letI : Fact (0 < L n) := hL₀ n
    exact rareCenteredSmoothedPotential_apply_kernel (L n) hm hα (pow_pos (hρ n) 2) ((U n).operator (ω n)) u
  obtain ⟨D₀,γ₀,hD₀,hγ₀,hPhysical⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    have h := hr₀.mul hRel
    rw [zero_mul] at h
    refine h.congr fun n ↦ ?_
    change r n*(ρ n/r n) = ρ n
    field_simp [(hr n).ne']
  have hπ := hρ₀.const_mul (2*Real.pi)
  rw [mul_zero] at hπ
  have hTime := ((hρ₀.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hTime
  have hPhys : ∀ᶠ n in atTop, ∀ x y, ‖physicalHeatSmoothedKernel (ht n) (V n) (x,y)‖ ≤
      D₀*(ρ n)⁻¹^6*Real.exp (-(γ₀*(dist x y/ρ n))) := by
    filter_upwards [hGap,hρ₀.eventually_le_const zero_lt_one,hπ.eventually_le_const zero_lt_one,
      hTime.eventually_le_const zero_lt_one] with n hG hr₁ hπ hTime
    intro x y
    simpa only [V,ht,neg_mul] using hPhysical (hρ n) hr₁ hπ hTime (U n) (ω n) hG x y
  have hRat : ∀ᶠ n in atTop, η/2 ≤ ρ n/r n ∧ ρ n/r n ≤ 2*η := by
    have h₁ := hRel.eventually (Ioi_mem_nhds (half_lt_self hη))
    have h₂ := hRel.eventually (Iio_mem_nhds (by linarith only [hη] : η < 2*η))
    exact (h₁.and h₂).mono fun _ h ↦ ⟨h.1.le,h.2.le⟩
  have hInv (n : ℕ) (hn : η/2 ≤ ρ n/r n ∧ ρ n/r n ≤ 2*η) :
      1/(2*η) ≤ r n/ρ n ∧ r n/ρ n ≤ 2/η := by
    have hr' := hr n
    have hρ' := hρ n
    have h1 := (le_div_iff₀ hr').mp hn.1
    have h2 := (div_le_iff₀ hr').mp hn.2
    constructor
    · apply (le_div_iff₀ hρ').mpr
      rw [one_div,mul_comm,← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h2])
    · apply (div_le_iff₀ hρ').mpr
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hη).mpr (by linarith only [h1])
  obtain ⟨J,hJ,hSchur⟩ := exists_norm_heat_smoothed_le_of_roughEnvelope
  let Z := D₀*(max 1 (16/γ₀))^16
  have hZ : 0 ≤ Z := mul_nonneg hD₀ (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  let C₀ := B+J*Z*(2/η)^2
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hNorm : ∀ᶠ n in atTop, ‖P n‖ ≤ C₀ := by
    filter_upwards [hPhys,hRat] with n hD nRat
    letI : Fact (0 < L n) := hL₀ n
    let Q := torusFourierHeat (α*(ρ n)^2) (ht n).le * V n *
      torusFourierHeat (α*(ρ n)^2) (ht n).le
    have hEnv (x y : UnitTorus) : physicalRoughKernelEnvelope (ht n) (ρ n) (V n) x y ≤ Z := by
      unfold physicalRoughKernelEnvelope
      refine (mul_le_mul_of_nonneg_left (hD x y) (by positivity)).trans ?_
      have he : (ρ n)^6*(1+dist x y/ρ n)^16*(D₀*(ρ n)⁻¹^6*Real.exp (-(γ₀*(dist x y/ρ n)))) =
          D₀*((1+dist x y/ρ n)^16*Real.exp (-(γ₀*(dist x y/ρ n)))) := by field_simp [(hρ n).ne']; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (rareRoughProfile_poly_mul_exp_le hγ₀
        (div_nonneg dist_nonneg (hρ n).le)) hD₀
    have hQ : ‖Q‖ ≤ J*(ρ n)⁻¹^2*Z := hSchur (ht n) (hρ n) hZ (V n) hEnv
    have hOp : rareScaledSmoothedPotential (L n) m α ((ρ n)^2) hm hα.le (pow_pos (hρ n) 2)
        ((U n).operator (ω n)) = (((r n)^2 : ℝ):ℂ) • rareTransportOperator (L n) Q := by
      dsimp only [rareScaledSmoothedPotential,Q,V,r]
      rw [terminalSmoothing_eq_torusFourierHeat,← Complex.ofReal_inv,inv_pow]
    have hh := rareCenteredRealize_norm_le
      (rareScaledSmoothedPotential (L n) m α ((ρ n)^2) hm hα.le (pow_pos (hρ n) 2) ((U n).operator (ω n)))
    change ‖P n‖ ≤ _ at hh
    have hScaled : ‖(((r n)^2 : ℝ):ℂ) • rareTransportOperator (L n) Q‖ ≤ (r n)^2*‖Q‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
      rw [ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (((rareTransportOperator (L n) Q).le_opNorm f).trans_eq (by rw [rareTransportOperator_norm]))
        (sq_nonneg _)
    rw [hOp] at hh
    refine (hh.trans hScaled).trans ((mul_le_mul_of_nonneg_left hQ (sq_nonneg _)).trans ?_)
    have he : (r n)^2*(J*(ρ n)⁻¹^2*Z) = J*Z*(r n/ρ n)^2 := by rw [div_pow]; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (hr n).le (hρ n).le) (hInv n nRat).2 2) (mul_nonneg hJ hZ)).trans
      (le_add_of_nonneg_left hB.le)
  have hCompact (M : ℝ) : ∃ A γ : ℝ, 0 ≤ A ∧ 0 < γ ∧ ∀ᶠ n in atTop, ∀ x y,
      y ∈ closedBall (0:Coordinates 4) M → ‖K n (x,y)‖ ≤ A*Real.exp (-(γ*‖x‖)) := by
    let A := D₀*(2/η)^6*Real.exp (γ₀*(2*max M 0/η))
    let γ := γ₀/(2*η)
    refine ⟨A,γ,by dsimp only [A]; positivity,by dsimp only [γ]; positivity,?_⟩
    filter_upwards [hPhys,hRat] with n hD nRat
    letI : Fact (0 < L n) := hL₀ n
    intro x y hy
    by_cases hxy : x ∈ centeredFundamentalCell4 (L n) ∧ y ∈ centeredFundamentalCell4 (L n)
    · have hRad (w : Coordinates 4) (hw : w ∈ centeredFundamentalCell4 (L n)) :
          dist (X n w) 0 = r n*‖w‖ := by
        change dist (rareRoughCellProjection (L n)⁻¹ 0 w) 0 = _
        rw [rareRoughCellProjection,zero_add,← rareTorusDilation_projection,
          rareTorusDilation_dist_zero,rareCenteredRepresentative_projection (L n) hw]
      have hy' : ‖y‖ ≤ max M 0 :=
        ((dist_zero_right y) ▸ Metric.mem_closedBall.mp hy).trans (le_max_left _ _)
      have hd := dist_triangle (X n x) (X n y) (0:UnitTorus)
      rw [hRad x hxy.1,hRad y hxy.2] at hd
      have hd' : (r n/ρ n)*‖x‖-(r n/ρ n)*‖y‖ ≤ dist (X n x) (X n y)/ρ n := by
        rw [← mul_sub]
        apply (le_div_iff₀ (hρ n)).mpr
        have he : (r n / ρ n * (‖x‖-‖y‖)) * ρ n = r n*‖x‖-r n*‖y‖ := by
          field_simp [(hρ n).ne']
          <;> ring
        rw [he]
        linarith only [hd]
      obtain ⟨hlo,hhi⟩ := hInv n nRat
      have hLower : (1/(2*η))*‖x‖-(2/η)*max M 0 ≤ dist (X n x) (X n y)/ρ n :=
        (sub_le_sub (mul_le_mul_of_nonneg_right hlo (norm_nonneg _))
          (mul_le_mul hhi hy' (norm_nonneg _) (by positivity))).trans hd'
      have hExp : Real.exp (-(γ₀*(dist (X n x) (X n y)/ρ n))) ≤
          Real.exp (γ₀*(2*max M 0/η))*Real.exp (-(γ*‖x‖)) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        have h := mul_le_mul_of_nonneg_left hLower hγ₀.le
        have he : γ₀*((1/(2*η))*‖x‖-(2/η)*max M 0) =
            γ*‖x‖-γ₀*(2*max M 0/η) := by dsimp only [γ]; ring
        rw [he] at h
        linarith only [h]
      have hAmp : (r n/ρ n)^6 ≤ (2/η)^6 := pow_le_pow_left₀ (div_nonneg (hr n).le (hρ n).le) hhi _
      simp only [K,rareCenteredSmoothedPotentialKernel,if_pos hxy,norm_mul,Complex.norm_real]
      change ‖(r n)^6‖*‖physicalHeatSmoothedKernel (ht n) (V n) (X n x,X n y)‖ ≤ _
      rw [Real.norm_of_nonneg (pow_nonneg (hr n).le 6)]
      refine (mul_le_mul_of_nonneg_left (hD (X n x) (X n y)) (pow_nonneg (hr n).le _)).trans ?_
      have he : (r n)^6*(D₀*(ρ n)⁻¹^6*Real.exp (-(γ₀*(dist (X n x) (X n y)/ρ n)))) =
          D₀*(r n/ρ n)^6*Real.exp (-(γ₀*(dist (X n x) (X n y)/ρ n))) := by rw [div_pow]; ring
      rw [he]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hAmp hD₀) hExp (Real.exp_pos _).le
        (by positivity)).trans_eq (by dsimp only [A]; ring)
    · simp [K,rareCenteredSmoothedPotentialKernel,hxy,show 0 ≤ A*Real.exp (-(γ*‖x‖)) by positivity]
  intro u v hu
  exact tendsto_rareProfile_kernel_operators_of_bounds K V₀ hMeas hV₀ hLimit P S hC₀ hNorm
    (hS.trans (le_add_of_nonneg_right (by positivity))) hP hS' hCompact u v hu

end FixedMass
