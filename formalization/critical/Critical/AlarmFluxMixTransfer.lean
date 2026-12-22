import Critical.AlarmFluxMixEnvelope
import Critical.AlarmFluxMixed

/-! The two inserted random factors can be estimated separately
with the same polynomial weight. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {A B D c w H : ℝ} {M : Test} {F G : Z → Test}

theorem mixed_transfer (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ {w A B H : ℝ}, 0 < w → 0 < A → 0 < B →
    ∀ {M : Test}, Link M w D c →
    ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {F G : Z → Test},
    Measurable (joint F) → Measurable (joint G) → (∀ z p, |F z p| ≤ H) → (∀ z p, |G z p| ≤ H) →
    Fourth μ F w A → Fourth μ G w B → ∀ x y,
    (∫ z, |w^6*(1+dist x y/w)^16 * mixed (F z) M (G z) (x,y)|^2 ∂μ) ≤
      (T*(A*B))^2 := by
  obtain ⟨C,hC,hConv⟩ := exists_integral_physicalNonlinearWeight_convolution_le
  have h₀ := loss_nonneg c
  let d := D*loss c+1
  have hD : 0 < d := by unfold d; positivity
  refine ⟨d*C^2,by positivity,?_⟩
  intro w A B H hw ha hb M hm Z _ μ _ F G hF hG hf hg h₁ h₂ x y
  letI : Fact (0 < (1:ℝ)/w) := ⟨by positivity⟩
  let W (p : space) := physicalNonlinearWeight w (dist p.1 p.2)
  have hwc : Continuous W := continuous_physicalNonlinearWeight_dist hw
  have hp (p : space) : 0 < W p := by unfold W physicalNonlinearWeight; positivity
  let g (p : space) := d*w⁻¹^2*W p
  have hg' (p : space) : 0 < g p := by unfold g; have := hp p; positivity
  have hm' (p : space) : |M p| ≤ g p := by
    refine (hm p.1 p.2).trans ((mul_le_mul_of_nonneg_left (edge_polynomial hc hw p.1 p.2)
      (by positivity)).trans ?_)
    change D*w⁻¹^2*(loss c*W p) ≤ _
    rw [show D*w⁻¹^2*(loss c*W p) = (D*loss c)*w⁻¹^2*W p by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) (hp p).le
  have hh := mixed_square hw ha hb hF hG hf hg h₁ h₂ M g (continuous_const.mul hwc)
    hg' hm' x y
  have hs : |∫ p : space, weightAt w A (x,p.1)*g p*weightAt w B (p.2,y) ∂haar| ≤
      A/w^6*(d*w⁻¹^2)*(B/w^6)*(C*w^4)^2 * W (x,y) := by
    refine le_trans (abs_integral_triple_kernel_le volume (weightAt w A) g (weightAt w B) W
      (weight_cont hw _) (continuous_const.mul hwc) (weight_cont hw _) hwc
      (fun p => (hp p).le) (div_nonneg ha.le (by positivity))
      (by positivity : 0 ≤ d*w⁻¹^2) (div_nonneg hb.le (by positivity))
      (by positivity : 0 ≤ C*w^4) x y
      (fun u => (abs_of_pos (weight_pos hw ha (x,u))).le)
      (fun p => (abs_of_pos (hg' p)).le)
      (fun v => (abs_of_pos (weight_pos hw hb (v,y))).le) (hConv hw)) ?_
    exact le_of_eq (by ring)
  let a := w^6*(1+dist x y/w)^16
  have he (z) : |w^6*(1+dist x y/w)^16*mixed (F z) M (G z) (x,y)|^2 =
      a^2 * |mixed (F z) M (G z) (x,y)|^2 := by
    rw [abs_mul,abs_of_pos (show 0 < a by unfold a; positivity),mul_pow]
  simp_rw [he]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [← sq_abs (∫ p : space, weightAt w A (x,p.1)*g p*weightAt w B (p.2,y) ∂haar)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs 2) (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  unfold a W physicalNonlinearWeight
  dsimp only
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark
