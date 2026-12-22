import FixedMass.PhysicalRoughCutoffMoments
import FixedMass.PhysicalRoughCutoffTail

/-! Doubling the heat time on both sides at a fixed spatial scale.
The positive weighted heat measure is the one used in
`FixedMass.PhysicalRoughCutoffMoments` for the change of cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Filter Set Function
open scoped FixedMass Topology InnerProductSpace NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 185000


local instance peelUnitTorusNegInvariant : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  change Measure.map (fun x : Fin 4 → AddCircle (1 : ℝ) ↦ -x) volume = volume
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle (1 : ℝ))))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle (1 : ℝ))))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle (1 : ℝ))))).map_eq

private def peelDensity (R s : ℝ) (u : UnitTorus) : ℝ :=
  uvScaledRelativeWeight R 16 u * compactTorusHeat4 1 s u

private theorem peelDensity_nonneg {R : ℝ} (hR : 0 < R) (s : ℝ) (u : UnitTorus) :
    0 ≤ peelDensity R s u :=
  mul_nonneg (zero_le_one.trans (uvScaledRelativeWeight_one_le hR 16 u)) (periodHeat4Real_nonneg _ _ _)

private theorem peelDensity_continuous (R : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (peelDensity R s) :=
  (uvScaledRelativeWeight_continuous R 16 1).mul (uvCompactTorusHeat4_continuous hs)

private def peelMeasure (R s : ℝ) : Measure UnitTorus :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (peelDensity R s u))

private theorem peelMeasure_finite (R : ℝ) {s : ℝ} (hs : 0 < s) :
    IsFiniteMeasure (peelMeasure R s) := by
  obtain ⟨D,hD⟩ := (isCompact_range (peelDensity_continuous R hs)).bddAbove
  apply isFiniteMeasure_withDensity
  have h := lintegral_mono (μ := (volume : Measure UnitTorus)) (g := fun _ ↦ ENNReal.ofReal D)
    (fun u ↦ ENNReal.ofReal_le_ofReal (hD ⟨u,rfl⟩))
  rw [lintegral_const] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

private theorem peelMeasure_integral {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (f : UnitTorus → ℝ) :
    (∫ u, f u ∂peelMeasure R s) = ∫ u, peelDensity R s u * f u := by
  rw [peelMeasure,integral_withDensity_eq_integral_toReal_smul
    (peelDensity_continuous R hs).measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (peelDensity_nonneg hR s _),smul_eq_mul]

private theorem peelMeasure_mass_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R s : ℝ}, 0 < R → 0 < s → s ≤ R^2 →
      (peelMeasure R s).real univ ≤ B := by
  obtain ⟨J,hJ,hHeat⟩ := compactTorusHeat4_scaled_weighted 16
  refine ⟨J*2^16,by positivity,?_⟩
  intro R s hR hs hS
  have hSqrt : Real.sqrt s ≤ R := (Real.sqrt_le_iff).2 ⟨hR.le,hS⟩
  have hRatio : Real.sqrt s / R ≤ 1 := (div_le_one hR).2 hSqrt
  have hMass := peelMeasure_integral hR hs (fun _ ↦ 1)
  rw [integral_const,smul_eq_mul,mul_one] at hMass
  simp only [mul_one] at hMass
  rw [hMass]
  exact (hHeat hR hs).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 1+Real.sqrt s/R ≤ 2 by linarith only [hRatio]) 16) hJ)

private theorem shifted_physicalRoughEnvelope_integral {t r R s : ℝ} (ht : 0 < t)
    (hR : 0 < R) (hs : 0 < s) (V : UnitTorusOperator) (x : UnitTorus) :
    physicalRoughSmoothedEnvelope ht r R s V x =
      ∫ u, physicalRoughKernelSupremum ht r V (x-u) ∂peelMeasure R s := by
  rw [peelMeasure_integral hR hs]
  let F (u : UnitTorus) := peelDensity R s u * physicalRoughKernelSupremum ht r V (x-u)
  change physicalRoughSmoothedEnvelope ht r R s V x = ∫ u, F u
  rw [← integral_sub_left_eq_self F volume x]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change (peelDensity R s (x-z)) * physicalRoughKernelSupremum ht r V z = F (x-z)
    dsimp only [F]
    rw [show x-(x-z) = z by abel]


private theorem peel_integral_point {w t : ℝ} (hw : 0 < w) (ht : 0 < t)
    (V : UnitTorusOperator) (x y : UnitTorus) :
    physicalRoughKernelEnvelope (add_pos ht ht) w V x y ≤
      (peelMeasure w t).real univ * ∫ u, physicalRoughKernelSupremum ht w V (x-u)
        ∂peelMeasure w t := by
  have hm := peelMeasure_integral hw ht (fun _ ↦ 1)
  simp only [integral_const,smul_eq_mul,mul_one] at hm
  have hh := weighted_physicalHeatSmoothedKernel_le_smoothedEnvelope ht ht hw le_rfl V x y
  rw [uvScaledRelativeWeight,show dist (x-y) 0 = dist x y by simp only [dist_eq_norm,sub_zero]] at hh
  rw [physicalRoughKernelEnvelope, mul_assoc, hm,
    ← shifted_physicalRoughEnvelope_integral ht hw ht]
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hw.le 6)).trans_eq ?_
  unfold peelDensity
  field_simp

/-- Uniform moment propagation using one extra equal heat step, with no change in
the potential. The two factors of weighted heat mass are independent of scale. -/
theorem peel_moment :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w t : ℝ}, 0 < w → ∀ ht : 0 < t, t ≤ w^2 →
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator}, (∀ u, Measurable fun z => V z u) →
      ∀ {D b : ℝ}, 0 ≤ b → (∀ z x, physicalRoughKernelSupremum ht w (V z) x ≤ D) →
      ∀ {p : ℕ}, 0 < p → (∀ x, eLpNorm (fun z => physicalRoughKernelSupremum ht w (V z) x)
        p μ ≤ ENNReal.ofReal b) →
      ∀ x y, eLpNorm (fun z => physicalRoughKernelEnvelope (add_pos ht ht) w (V z) x y)
        p μ ≤ ENNReal.ofReal (B*b) := by
  obtain ⟨J,hJ,hMass⟩ := peelMeasure_mass_le
  refine ⟨J*J,by positivity,?_⟩
  intro w t hw ht hs Z _ μ _ V hm D b hb hd p hp hmo x y
  let ν := peelMeasure w t
  letI : IsFiniteMeasure ν := peelMeasure_finite w ht
  have hν : ν.real univ ≤ J := hMass hw ht hs
  have hm' : Measurable (fun q : Z × (UnitTorus × UnitTorus) ↦
      physicalHeatSmoothedKernel ht (V q.1) q.2) := by
    change Measurable ((fun q : (UnitTorus × UnitTorus) × Z ↦ physicalHeatSmoothedKernel ht (V q.2) q.1) ∘ Prod.swap)
    exact (measurable_physicalHeatKernelField ht V hm).comp measurable_swap
  let F (z : Z) (u : UnitTorus) := physicalRoughKernelSupremum ht w (V z) (x-u)
  have hF : Measurable (uncurry F) := by
    let a (q : Z × UnitTorus) : Z × UnitTorus := (q.1,x-q.2)
    have ha₂ : Measurable (fun q : Z × UnitTorus ↦ x-q.2) := measurable_const.sub measurable_snd
    have ha : Measurable a := measurable_fst.prodMk ha₂
    change Measurable ((fun q : Z × UnitTorus ↦ physicalRoughKernelSupremum ht w (V q.1) q.2) ∘ a)
    exact (measurable_physicalRoughKernelSupremum_joint ht hw V hm').comp ha
  have hF₀ (z : Z) (u : UnitTorus) : 0 ≤ F z u :=
    physicalRoughKernelSupremum_nonneg ht hw (V z) _
  let Y (z : Z) := ∫ u, F z u ∂ν
  have hY : eLpNorm Y p μ ≤ ENNReal.ofReal (J*b) :=
    (eLpNorm_integral_le_of_uniform μ ν F hF hF₀ hb
      (.of_forall fun z u => hd z _) hp (fun u => hmo _)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hν hb))
  have hX : ∀ᵐ z ∂μ, ‖physicalRoughKernelEnvelope (add_pos ht ht) w (V z) x y‖ ≤ (J • Y) z :=
    .of_forall fun z => by
      have hxx : 0 ≤ physicalRoughKernelEnvelope (add_pos ht ht) w (V z) x y := by
        unfold physicalRoughKernelEnvelope
        positivity
      rw [Real.norm_of_nonneg hxx]
      change _ ≤ J * ∫ u, F z u ∂ν
      exact (peel_integral_point hw ht (V z) x y).trans
        (mul_le_mul_of_nonneg_right hν (integral_nonneg (hF₀ z)))
  refine (eLpNorm_mono_ae_real hX).trans ?_
  rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg hJ]
  exact (mul_le_mul_left' hY _).trans_eq (by rw [← ENNReal.ofReal_mul hJ,mul_assoc])

end Critical.Shield.Alarm.OffBall.Source


