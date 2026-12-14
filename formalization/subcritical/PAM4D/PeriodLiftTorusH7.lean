import PAM4D.PeriodLiftTorusCoeff
import PAM4D.TorusTimeH7Element

/-! Match the period-lift Sobolev coordinates to the physical compact
operator H⁻⁷ coordinates before passing to the whole-space topology. -/

open Function MeasureTheory VectorFourier
open scoped BigOperators ENNReal InnerProductSpace SchwartzMap

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

def periodLiftOperatorGridEquiv : (Grid 4 × Grid 4) ≃ Grid 8 :=
  ((Equiv.refl (Grid 4)).prodCongr (Equiv.neg (Grid 4))).trans (periodLiftEndpointJoin ℤ).toEquiv

@[simp] theorem periodLiftOperatorGridEquiv_apply (k l : Grid 4) :
    periodLiftOperatorGridEquiv (k,l) = periodLiftOperatorGrid k l := rfl

def periodLiftH5Eval (kl : Grid 4 × Grid 4) : TorusOperatorH5 →L[ℂ] ℂ :=
  (show TorusOperatorH5 →ₗ[ℂ] ℂ from
    { toFun := fun U => U kl
      map_add' := fun U V => by simp only [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c U => by simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }).mkContinuous
    1 (fun U => by
      simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) U kl)

omit [Fact (0 < L)] in
theorem periodLiftH7Damp_eq_ratio (σ : ℝ) (k l : Grid 4) :
    periodLiftH7Damp σ (gridPoint (2*Real.pi/L) (periodLiftOperatorGrid k l)) =
      (Real.sqrt (torusResidualH7toH5Weight L (σ,(k,l))) : ℂ) *
        (Real.sqrt (torusOperatorH5Weight L k l) : ℂ) := by
  let d := 2 * Real.pi / L
  let B := 1 + (∑ j, (gridPoint d k j)^2) + (∑ j, (gridPoint d l j)^2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hB' : 0 < B + σ^2 := by positivity
  have hBase : periodLiftSpaceTimeBase σ (gridPoint d (periodLiftOperatorGrid k l)) = B + σ^2 := by
    unfold periodLiftSpaceTimeBase bracketSq B
    rw [Fin.sum_univ_add (a := 4) (b := 4)]
    simp only [gridPoint, periodLiftOperatorGrid, periodLiftEndpointJoin_castAdd,
      periodLiftEndpointJoin_natAdd, Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq]
    ring
  rw [periodLiftH7Damp, hBase]
  change (((Real.sqrt (B + σ^2))⁻¹ ^ 7 : ℝ) : ℂ) =
    (Real.sqrt ((B+σ^2)^(-7 : ℝ) / B^(-5 : ℝ)) : ℂ) * (Real.sqrt (B^(-5 : ℝ)) : ℂ)
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg (Real.rpow_nonneg hB'.le _)
    (Real.rpow_nonneg hB.le _)), div_mul_cancel₀ _ (Real.rpow_pos_of_pos hB _).ne']
  congr 1
  simp only [Real.rpow_neg hB'.le, Real.rpow_natCast, Real.sqrt_inv, inv_pow]
  congr 1
  have hNon : 0 ≤ Real.sqrt (B+σ^2) ^ (7 : ℕ) := by positivity
  rw [← Real.sqrt_sq hNon, ← pow_mul,
    mul_comm (7 : ℕ), pow_mul, Real.sq_sqrt hB'.le]
  congr 1
  exact (Real.rpow_natCast (B+σ^2) 7).symm

def periodLiftTorusOperator {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ}
    (hK : Measurable K) {M : ℝ → ℝ} (hM : ∀ t z, ‖K (t,z)‖ ≤ M t) (t : ℝ) :
    PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  boundedIntegralKernelOperator (hK.comp (measurable_const.prodMk measurable_id))
    ((norm_nonneg (K (t,0))).trans (hM t 0)) (hM t)

theorem periodLiftTorusOperator_stronglyMeasurable {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ}
    (hK : Measurable K) {M : ℝ → ℝ} (hM : ∀ t z, ‖K (t,z)‖ ≤ M t) :
    StronglyMeasurable (periodLiftTorusOperator hK hM) := by
  let μ : Measure (PAMTorus L) := volume
  letI : MeasurableSpace.CountablyGenerated (PAMTorus L) := BorelSpace.countablyGenerated
  exact stronglyMeasurable_boundedIntegralKernelOperator_family (μ := μ) hK
    (fun t => (norm_nonneg (K (t,0))).trans (hM t 0)) hM

theorem periodLiftTorusOperator_timeH5_integrable (hL : 1 ≤ L)
    {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ} (hK : Measurable K)
    {M : ℝ → ℝ} (hM : ∀ t z, ‖K (t,z)‖ ≤ M t) (hMI : Integrable M) :
    Integrable (fun t => torusOperatorKernelH5 hL (periodLiftTorusOperator hK hM t)) := by
  let μ : Measure (PAMTorus L) := volume
  let D := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  let E := (μ Set.univ ^ ((1 / 2 : ℝ))).toReal
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hOp (t : ℝ) : ‖periodLiftTorusOperator hK hM t‖ ≤ D * (M t * E) := by
    unfold periodLiftTorusOperator boundedIntegralKernelOperator
    apply LinearMap.mkContinuous_norm_le
    exact mul_nonneg hD (mul_nonneg ((norm_nonneg (K (t,0))).trans (hM t 0)) hE)
  obtain ⟨C,hC,h⟩ := torusOperatorKernelH5_norm_le
  refine (hMI.const_mul ((C*L^2)*D*E)).mono'
    ((continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable
      (periodLiftTorusOperator_stronglyMeasurable hK hM)).aestronglyMeasurable (.of_forall fun t => ?_)
  refine ((h L hL _).trans (mul_le_mul_of_nonneg_left (hOp t) (mul_nonneg hC (sq_nonneg _)))).trans_eq ?_
  ring

def periodLiftTorusKernelTime (L : ℝ) (K : ℝ × (PAMTorus L × PAMTorus L) → ℂ)
    (z : ℝ × Coordinates 8) : ℂ :=
  periodLiftTorusKernel L (fun x => K (z.1,x)) z.2

theorem periodLiftCellH7Coeff_torusOperator (hL : 1 ≤ L)
    {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ} (hK : Measurable K)
    {M : ℝ → ℝ} (hM : ∀ t z, ‖K (t,z)‖ ≤ M t) (hMI : Integrable M)
    (σ : ℝ) (k l : Grid 4) :
    periodLiftCellH7Coeff L (periodLiftTorusKernelTime L K) σ (periodLiftOperatorGrid k l) =
      torusTimeH7Coord L (fun t => torusOperatorKernelH5 hL (periodLiftTorusOperator hK hM t)) (σ,(k,l)) := by
  let F (t : ℝ) := torusOperatorKernelH5 hL (periodLiftTorusOperator hK hM t)
  let A (t : ℝ) := periodLiftCellFourierCoeff L (periodLiftTorusKernelTime L K) (periodLiftOperatorGrid k l) t
  let W : ℂ := Real.sqrt (torusOperatorH5Weight L k l)
  have hA (t : ℝ) : A t = torusOperatorKernelCoeff (periodLiftTorusOperator hK hM t) k l :=
    periodLiftCellFourierCoeff_boundedIntegralKernel (hK.comp (measurable_const.prodMk measurable_id))
      ((norm_nonneg (K (t,0))).trans (hM t 0)) (hM t) k l t
  have hI : Integrable F := periodLiftTorusOperator_timeH5_integrable hL hK hM hMI
  have hEval : angularKernelFourier F σ (k,l) = W * angularFourier A σ := by
    let P (t : ℝ) := Complex.exp (↑(-(σ*t)) * Complex.I)
    change (periodLiftH5Eval (k,l)) (∫ t, P t • F t) = _
    have hPhase : Continuous P := by unfold P; fun_prop
    have hIF : Integrable (fun t => P t • F t) := by
      refine hI.norm.mono' (hPhase.measurable.aestronglyMeasurable.smul hI.aestronglyMeasurable)
        (.of_forall fun t => ?_)
      simp only [P, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]
    rw [← ContinuousLinearMap.integral_comp_comm _ hIF, angularFourier_integral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [map_smul]
    change Complex.exp (↑(-(σ*t)) * Complex.I) * F t (k,l) = _
    rw [show F t (k,l) = W * A t by
      rw [hA, torusOperatorKernelH5_apply]; rfl]
    ring
  unfold periodLiftCellH7Coeff torusTimeH7Coord
  rw [periodLiftH7Damp_eq_ratio, mul_assoc]
  exact congrArg ((Real.sqrt (torusResidualH7toH5Weight L (σ,(k,l))) : ℂ) * ·) hEval.symm

theorem periodLiftTorusKernelTime_measurable
    {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ} (hK : Measurable K) :
    Measurable (periodLiftTorusKernelTime L K) := by
  have hr := (periodLiftEndpointJoin ℝ).symm.measurable
  have hp := (torusProjection4_measurePreserving L).measurable
  exact hK.comp (measurable_fst.prodMk
    (((hp.comp measurable_fst).prodMk (hp.comp measurable_snd)).comp (hr.comp measurable_snd)))

theorem periodLiftTorusKernelTime_periodic (K : ℝ × (PAMTorus L × PAMTorus L) → ℂ)
    (t : ℝ) (u : Coordinates 8) (q : Grid 8) :
    periodLiftTorusKernelTime L K (t,u+gridPoint L q) = periodLiftTorusKernelTime L K (t,u) := by
  have h (x : ℝ) (m : ℤ) : (↑(x + L*m) : AddCircle L) = (x : AddCircle L) := by
    rw [AddCircle.coe_add, show (↑(L*m) : AddCircle L) = 0 from (AddCircle.coe_eq_zero_iff L).mpr
      ⟨m,by rw [zsmul_eq_mul, mul_comm]⟩, add_zero]
  let e := (periodLiftEndpointJoin ℝ).symm
  have h₁ : torusProjection4 L (e (u+gridPoint L q)).1 = torusProjection4 L (e u).1 := by
    funext j
    unfold e
    simp only [torusProjection4, periodLiftEndpointJoin_symm_fst, Pi.add_apply, gridPoint]
    exact h _ _
  have h₂ : torusProjection4 L (e (u+gridPoint L q)).2 = torusProjection4 L (e u).2 := by
    funext j
    unfold e
    simp only [torusProjection4, periodLiftEndpointJoin_symm_snd, Pi.add_apply, gridPoint]
    exact h _ _
  change K (t,torusProjection4 L (e (u+gridPoint L q)).1,torusProjection4 L (e (u+gridPoint L q)).2) =
    K (t,torusProjection4 L (e u).1,torusProjection4 L (e u).2)
  rw [h₁,h₂]

def periodLiftTorusWeightedAngularH7 (L : ℝ) (η : Coordinates 8 → ℂ)
    (K : ℝ × (PAMTorus L × PAMTorus L) → ℂ) (z : ℝ × Coordinates 8) : ℂ :=
  periodLiftH7Damp z.1 z.2 *
    periodLiftAngularSpaceTimeFourier (fun x => η x.2 * periodLiftTorusKernelTime L K x) z.1 z.2

/-- The literal periodically lifted and spatially weighted time kernel
has angular H⁻⁷ energy bounded by the compact operator H⁻⁷ energy,
with a fixed Schwartz weight and no period loss. -/
theorem periodLiftTorusWeightedAngularH7_energy_bound (η : 𝓢(Coordinates 8, ℂ)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
      {K : ℝ × (PAMTorus L × PAMTorus L) → ℂ} (hK : Measurable K)
      {M : ℝ → ℝ} (hM : ∀ t z, ‖K (t,z)‖ ≤ M t), Integrable M →
        (∫⁻ z : ℝ × Coordinates 8, ENNReal.ofReal
            (‖periodLiftTorusWeightedAngularH7 L η K z‖ ^ 2)
            ∂((volume : Measure ℝ).prod volume)) ≤
          C * ∫⁻ z, ENNReal.ofReal
            (‖torusTimeH7Coord L (fun t => torusOperatorKernelH5 hL (periodLiftTorusOperator hK hM t)) z‖ ^ 2)
            ∂torusResidualFrequencyMeasure := by
  obtain ⟨C,hC,h⟩ := periodLiftH7Fourier_schwartz_energy_bound η
  refine ⟨C,hC,?_⟩
  intro L hL₀ hL K hK M hM hI
  let F (t : ℝ) := torusOperatorKernelH5 hL (periodLiftTorusOperator hK hM t)
  let a := periodLiftCellH7Coeff L (periodLiftTorusKernelTime L K)
  have hEq (σ : ℝ) (j : Grid 8) :
      a σ j = torusTimeH7Coord L F (σ,periodLiftOperatorGridEquiv.symm j) := by
    obtain ⟨⟨k,l⟩,rfl⟩ := periodLiftOperatorGridEquiv.surjective j
    rw [Equiv.symm_apply_apply]
    exact periodLiftCellH7Coeff_torusOperator hL hK hM hI σ k l
  have hF : StronglyMeasurable F := (continuous_torusOperatorKernelH5 hL).comp_stronglyMeasurable
    (periodLiftTorusOperator_stronglyMeasurable hK hM)
  have ham (j : Grid 8) : Measurable (fun σ => a σ j) := by
    simp_rw [hEq]
    exact (torusTimeH7Coord_measurable L hF).comp (measurable_id.prodMk measurable_const)
  have hsum (σ : ℝ) :
      (∑' j, ENNReal.ofReal (‖a σ j‖ ^ 2)) =
        ∫⁻ kl : Grid 4 × Grid 4, ENNReal.ofReal (‖torusTimeH7Coord L F (σ,kl)‖ ^ 2) ∂Measure.count := by
    rw [lintegral_count]
    simp_rw [hEq]
    exact periodLiftOperatorGridEquiv.symm.tsum_eq
      (fun kl : Grid 4 × Grid 4 => ENNReal.ofReal (‖torusTimeH7Coord L F (σ,kl)‖ ^ 2))
  have ha (σ : ℝ) : Summable (fun j => ‖a σ j‖ ^ 2) := by
    have hfin : (∑' j, ENNReal.ofReal (‖a σ j‖ ^ 2)) < ∞ := by
      rw [hsum]
      exact (torusTimeH7Coord_lintegral_spatial L σ F).trans_lt ENNReal.ofReal_lt_top
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin.ne
  have hPhysical (z : ℝ × Coordinates 8) :
      periodLiftTorusWeightedAngularH7 L η K z =
        periodLiftH7Fourier L (periodLiftSpatialFourier η) a z :=
    periodLiftAngularSpaceTimeFourier_periodic hL (periodLiftTorusKernelTime_measurable hK)
      (periodLiftTorusKernelTime_periodic K) (fun t u => hM t _) hI η z.1 z.2
  simp_rw [hPhysical]
  refine (h L hL a ham (.of_forall ha)).trans_eq ?_
  rw [torusResidualFrequencyMeasure, lintegral_prod _
    ((torusTimeH7Coord_measurable L hF).norm.pow_const 2).ennreal_ofReal.aemeasurable]
  simp_rw [hsum]

end PAM4D
