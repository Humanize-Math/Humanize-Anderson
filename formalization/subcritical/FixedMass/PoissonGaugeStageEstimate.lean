import FixedMass.PoissonReferenceGaugeAmplitude
import FixedMass.PhysicalReferenceCandidateInverse

/-! The spatial averaging and intensity factors in the local phase
transfer estimate. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance poissonGaugeStageEstimate_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem integrable_expected_localTorusEnergy_of_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set UnitTorus} (hE : MeasurableSet E) (u : Ω → UnitTorusL2) (hu : Measurable u)
    {T : ℝ} (hT : ∀ p, ‖u p‖^2 ≤ T) :
    Integrable (fun x : UnitTorus ↦ ∫ p, localTorusEnergy hE x (u p) ∂P) := by
  let e (z : UnitTorus × Ω) := (z.1,u z.2)
  have he : Measurable e := measurable_fst.prodMk (hu.comp measurable_snd)
  let F (z : UnitTorus × UnitTorusL2) := localTorusEnergy hE z.1 z.2
  have hF : Measurable F := measurable_localTorusEnergy hE
  have hi : Integrable (F ∘ e) ((volume : Measure UnitTorus).prod P) :=
    (integrable_const T).mono' (hF.comp he).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        change ‖localTorusEnergy hE z.1 (u z.2)‖ ≤ T
        have h₀ : 0 ≤ localTorusEnergy hE z.1 (u z.2) := sq_nonneg _
        rw [Real.norm_of_nonneg h₀]
        exact (localTorusEnergy_le hE z.1 (u z.2)).trans (hT z.2))
  exact hi.integral_prod_left

set_option maxHeartbeats 850000 in
/-- Once a local estimate for the centre insertion is proved, this
theorem gives the fourth-power spatial saving and the exact rate
factor of the physical Poisson interpolation. -/
theorem norm_physical_poisson_intensity_integral_insert_le
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (q : ScreeningRadius) (L : ℝ) {a σ C p₀ δ : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (hC : 0 ≤ C) (hp₀ : 0 ≤ p₀)
    (s : Finset J) (f : J → UnitTorusL2) (u : J → Ω → UnitTorusL2)
    (hU : ∀ j ∈ s, Measurable (u j)) (hBound : ∀ j ∈ s, ∀ p, ‖u j p‖ ≤ σ⁻¹*‖f j‖)
    (D : UnitTorus → ℂ) :
    let r := q.radius
    let hE := measurableSet_unitGaugeCube (0 : UnitTorus) r a
    (∀ x : UnitTorus, ‖D x‖ ≤ C*(r^2)⁻¹*p₀*(∑ j ∈ s,
      ((∫ p, localTorusEnergy hE x (u j p) ∂P) + r^4*localTorusEnergy hE x (f j)))+δ) →
    ‖((q.poissonRate L : ℝ) : ℂ)*(∫ x, D x)‖ ≤
      C*L^2*r⁻¹^2*p₀*(Real.sqrt a)^4*(σ⁻¹^2+r^4)*(∑ j ∈ s, ‖f j‖^2) +
        L^2*r⁻¹^4*δ := by
  intro r hE hD
  let E := unitGaugeCube (0 : UnitTorus) r a
  let B (j : J) := (σ⁻¹*‖f j‖)^2
  let G (j : J) (x : UnitTorus) := ∫ p, localTorusEnergy hE x (u j p) ∂P
  let H (j : J) (x : UnitTorus) := localTorusEnergy hE x (f j)
  let Z (x : UnitTorus) := ∑ j ∈ s, (G j x+r^4*H j x)
  let c := C*(r^2)⁻¹*p₀
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (sq_nonneg _))) hp₀
  have hr : r ≠ 0 := q.radius_pos.ne'
  have hUB (j : J) (hj : j ∈ s) (p : Ω) : ‖u j p‖^2 ≤ B j :=
    pow_le_pow_left₀ (norm_nonneg _) (hBound j hj p) _
  have hGI (j : J) (hj : j ∈ s) : Integrable (G j) volume :=
    integrable_expected_localTorusEnergy_of_bound hE (u j) (hU j hj) (hUB j hj)
  have hHI (j : J) : Integrable (H j) volume := by
    have h := integrable_expected_localTorusEnergy_of_bound (P := P) hE
      (fun _ ↦ f j) measurable_const (T := ‖f j‖^2) (fun _ ↦ le_rfl)
    simpa [H,integral_const,Measure.real] using h
  have hZI : Integrable Z volume := integrable_finset_sum s fun j hj ↦
    (hGI j hj).add ((hHI j).const_mul _)
  have hGE (j : J) (hj : j ∈ s) :
      (∫ x, G j x) ≤ (volume : Measure UnitTorus).real E * B j := by
    have hUI : Integrable (fun p ↦ ‖u j p‖^2) P :=
      (integrable_const (B j)).mono' ((continuous_norm.pow 2).measurable.comp (hU j hj)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hUB j hj p))
    rw [integral_expected_localTorusEnergy hE (u j) (hU j hj) hUI]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
        integral_mono hUI (integrable_const (B j)) (hUB j hj)) ENNReal.toReal_nonneg
  have hHE (j : J) : (∫ x, H j x) = (volume : Measure UnitTorus).real E*‖f j‖^2 :=
    integral_localTorusEnergy hE (f j)
  have hZ : (∫ x, Z x) ≤ (volume : Measure UnitTorus).real E *
      ((σ⁻¹)^2+r^4)*(∑ j ∈ s, ‖f j‖^2) := by
    rw [show (∫ x, Z x) = ∑ j ∈ s, ∫ x, G j x+r^4*H j x from
      integral_finset_sum s (fun j hj ↦ (hGI j hj).add ((hHI j).const_mul _))]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [integral_add (hGI j hj) ((hHI j).const_mul _),integral_const_mul,hHE j]
    calc
      _ ≤ (volume : Measure UnitTorus).real E*B j+r^4*((volume : Measure UnitTorus).real E*‖f j‖^2) :=
        add_le_add_right (hGE j hj) _
      _ = _ := by dsimp only [B]; ring
  have hD₁ : ‖∫ x, D x‖ ≤ c*(∫ x, Z x)+δ := by
    calc
      _ ≤ ∫ x, c*Z x+δ := norm_integral_le_of_norm_le
        ((hZI.const_mul c).add (integrable_const δ)) (ae_of_all _ hD)
      _ = _ := by
        rw [integral_add (hZI.const_mul c) (integrable_const δ),integral_const_mul,integral_const]
        simp [Measure.real,torusVolume4]
  have hR : (q.poissonRate L : ℝ) = L^2*r⁻¹^4 := rfl
  have hVol := volumeReal_unitGaugeCube_le 0 q.radius_pos ha
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (q.poissonRate L).coe_nonneg,hR]
  have hSum : 0 ≤ ∑ j ∈ s, ‖f j‖^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    _ ≤ (L^2*r⁻¹^4)*(c*((volume : Measure UnitTorus).real E *
        (σ⁻¹^2+r^4)*(∑ j ∈ s, ‖f j‖^2))+δ) :=
      mul_le_mul_of_nonneg_left
        (hD₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left hZ hc) _)) (by positivity)
    _ ≤ (L^2*r⁻¹^4)*(c*((r*Real.sqrt a)^4*(σ⁻¹^2+r^4)*(∑ j ∈ s, ‖f j‖^2))+δ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hVol (by positivity)) hSum) hc
    _ = _ := by
      dsimp only [c]
      field_simp [hr]
      ring

end FixedMass
