import FixedMass.PhysicalMarkedMixedTreeDerivative
import FixedMass.CumulantWeightedTransport
import FixedMass.PhysicalCumulantClock
import FixedMass.CumulantNormAlgebra
import PAM4D.TaggedThirdTransport

/-! Weighted estimates for the actual two marked tree attachments and
their derivatives at a later observation heat radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalMarkedMixedPlacement_diameter_le (markedFirst attachLeft : Bool) (d : UnitTorus) :
    uvVertexDiameter (Fin.cons (α := fun _ => UnitTorus) 0 (physicalMarkedMixedPlacement markedFirst attachLeft d)) ≤ dist d 0 := by
  let a := Fin.cons (α := fun _ => UnitTorus) 0 (physicalMarkedMixedPlacement markedFirst attachLeft d)
  have ha (j : Fin 4) : a j = 0 ∨ a j = d := by
    refine Fin.cases (Or.inl rfl) (fun i => ?_) j
    change physicalMarkedMixedPlacement markedFirst attachLeft d i = 0 ∨
      physicalMarkedMixedPlacement markedFirst attachLeft d i = d
    cases markedFirst <;> cases attachLeft <;> fin_cases i <;> simp [physicalMarkedMixedPlacement]
  apply Finset.sup'_le
  intro ij _
  rcases ha ij.1 with h₁ | h₁ <;> rcases ha ij.2 with h₂ | h₂ <;>
    simp only [a,h₁,h₂,dist_self,dist_nonneg,dist_comm (0 : UnitTorus) d,le_refl]

theorem physicalMarkedMixedPlacement_weight_le {r : ℝ} (hr : 0 < r) (P : ℕ)
    (markedFirst attachLeft : Bool) (d : UnitTorus) :
    uvScaledExteriorWeight r P (physicalMarkedMixedPlacement markedFirst attachLeft d) ≤ uvScaledRelativeWeight r P d := by
  unfold uvScaledExteriorWeight uvScaledRelativeWeight
  exact pow_le_pow_left₀ (by linarith [div_nonneg (uvVertexDiameter_nonneg
    (Fin.cons 0 (physicalMarkedMixedPlacement markedFirst attachLeft d))) hr.le]) (add_le_add_left
    (div_le_div_of_nonneg_right (physicalMarkedMixedPlacement_diameter_le markedFirst attachLeft d) hr.le) 1) P

private theorem integrable_weighted_markedDisplacement {r : ℝ} (hr : 0 < r) (P : ℕ)
    {K : UnitTorus → ℝ} (hK : Integrable K) (hK₀ : ∀ d, 0 ≤ K d) :
    Integrable (fun d => uvScaledRelativeWeight r P d*K d) := by
  let w := uvScaledRelativeWeight (L := 1) r P
  have hw (d : UnitTorus) : 0 ≤ w d := zero_le_one.trans (uvScaledRelativeWeight_one_le hr P d)
  have hwC := uvScaledRelativeWeight_continuous r P 1
  obtain ⟨B,hB⟩ := (isCompact_range hwC).bddAbove
  apply (hK.const_mul B).mono' (hwC.measurable.aestronglyMeasurable.mul hK.aestronglyMeasurable)
  exact .of_forall fun d => by
    change ‖w d*K d‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hw d) (hK₀ d))]
    exact mul_le_mul_of_nonneg_right (hB (mem_range_self d)) (hK₀ d)

set_option maxHeartbeats 2300000 in
theorem physicalMarkedTreeSmoothedPlacement_weighted {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (P : ℕ)
    {K : UnitTorus → ℝ} (hK : Integrable K) (hK₀ : ∀ d, 0 ≤ K d)
    (markedFirst attachLeft : Bool) :
    let Z := Fin 3 → UnitTorus
    let w := uvScaledExteriorWeight (n := 3) (L := 1) r P
    let g := compactDiagonalProfile4 (n := 3) 1 s
    let a := physicalMarkedMixedPlacement markedFirst attachLeft
    (∫ z : Z,w z*(∫ d,g (z-a d)*K d)) ≤
      (∫ z : Z,w z*g z)*(∫ d,uvScaledRelativeWeight r P d*K d) := by
  intro Z w g a
  let ν : Measure UnitTorus := volume
  let μ : Measure Z := volume
  let W := uvScaledRelativeWeight (L := 1) r P
  let G (p : Z × UnitTorus) := w p.1*(g (p.1-a p.2)*K p.2)
  have hw (z : Z) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z)
  have hg (z : Z) : 0 ≤ g z := compactDiagonalProfile4_nonneg 1 s z
  have hwM : Measurable w := (uvScaledExteriorWeight_continuous r P 1).measurable
  have hgM : Measurable g := compactDiagonalProfile4_measurable 1 s
  have haM : Measurable a := measurable_physicalMarkedMixedPlacement _ _
  obtain ⟨B,hB⟩ := (isCompact_range (uvScaledExteriorWeight_continuous (n := 3) r P 1)).bddAbove
  obtain ⟨D,hD⟩ := compactDiagonalProfile4_bounded (n := 3) 1 hs
  have hD' (x : Z) : g x ≤ D := by
    simpa only [g,Complex.norm_real,Real.norm_of_nonneg (compactDiagonalProfile4_nonneg 1 s x)] using hD x
  have hB₀ : 0 ≤ B := (hw 0).trans (hB (mem_range_self 0))
  have hKI : Integrable (fun p : Z × UnitTorus => K p.2) (μ.prod ν) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hK
  have hGI : Integrable G (μ.prod ν) := by
    refine (hKI.const_mul (B*D)).mono' ((hwM.comp measurable_fst).aestronglyMeasurable.mul
      ((hgM.comp (measurable_fst.sub (haM.comp measurable_snd))).aestronglyMeasurable.mul hKI.aestronglyMeasurable))
      (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ G p from mul_nonneg (hw _) (mul_nonneg (hg _) (hK₀ _)))]
    dsimp only [G]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hB (mem_range_self p.1)) (hD' _) (hg _) hB₀) (hK₀ _)
  have hWeighted (b : Z) : Integrable (fun z => w (z+b)*g z) μ := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound
      ((hwM.comp (measurable_id.add measurable_const)).mul hgM).aestronglyMeasurable (B*D) (.of_forall fun z => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (hw _) (hg _))]
    exact mul_le_mul (hB (mem_range_self _)) (hD' _) (hg _) hB₀
  have hBase : Integrable (fun z => w z*g z) μ := by simpa only [add_zero] using hWeighted 0
  have hKW := integrable_weighted_markedDisplacement hr P hK hK₀
  have hMass (d : UnitTorus) : (∫ z,G (z,d) ∂μ) ≤ (∫ z,w z*g z ∂μ)*(W d*K d) := by
    have hMP : MeasurePreserving (MeasurableEquiv.addLeft (a d)) μ μ :=
      volume_preserving_pi fun j => measurePreserving_add_left volume (a d j)
    have he := hMP.integral_comp' (fun z => G (z,d))
    change (∫ z,w (a d+z)*(g (a d+z-a d)*K d) ∂μ) = ∫ z,G (z,d) ∂μ at he
    rw [← he,← integral_mul_const]
    simp only [add_comm (a d),add_sub_cancel_right]
    refine integral_mono (by simpa only [mul_assoc] using (hWeighted (a d)).mul_const (K d))
      (hBase.mul_const _) fun z => ?_
    have h := (uvScaledExteriorWeight_add hr P z (a d)).trans (mul_le_mul_of_nonneg_left
      (physicalMarkedMixedPlacement_weight_le hr P markedFirst attachLeft d) (hw z))
    exact (mul_le_mul_of_nonneg_right h (mul_nonneg (hg _) (hK₀ _))).trans_eq (by ring)
  calc
    _ = ∫ z,∫ d,G (z,d) ∂ν ∂μ := integral_congr_ae (.of_forall fun z =>
      (integral_const_mul (μ := ν) (w z) (fun d => g (z-a d)*K d)).symm)
    _ = ∫ d,∫ z,G (z,d) ∂μ ∂ν := integral_integral_swap hGI
    _ ≤ ∫ d,(∫ z,w z*g z ∂μ)*(W d*K d) ∂ν := integral_mono hGI.integral_prod_right (hKW.const_mul _) hMass
    _ = _ := integral_const_mul _ _

theorem physicalMarkedMixedDensity_isFiniteMeasure (K : UnitTorus → ℝ)
    (hK : Integrable K) (hK₀ : ∀ d, 0 ≤ K d) (markedFirst attachLeft : Bool) :
    IsFiniteMeasure (((volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (K d))).map
      (physicalMarkedMixedPlacement markedFirst attachLeft)) := by
  let μ := (volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (K d))
  have hEnorm (d : UnitTorus) : ENNReal.ofReal (K d) = ‖K d‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hK₀ d)]
  letI : IsFiniteMeasure μ := ⟨by
    change (volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (K d)) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simp_rw [hEnorm]
    exact hasFiniteIntegral_iff_enorm.mp hK.hasFiniteIntegral⟩
  change IsFiniteMeasure (μ.map (physicalMarkedMixedPlacement markedFirst attachLeft))
  infer_instance

set_option maxHeartbeats 2600000 in
theorem exists_physicalMarkedTree_clockBounds {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R : ℝ}, 0 < r → r ≤ R → ∀ (markedFirst : Bool),
      scaledCumulantNorm (-2) R (physicalMarkedMixedTreeFixedHeat markedFirst (α*R^2) (r^2))+
        scaledCumulantNorm (-2) R (physicalMarkedMixedTreeFixedHeatDerivative markedFirst (α*R^2) (r^2)) ≤
        C*(r/R)^2 := by
  obtain ⟨A,hA,hFree⟩ := taggedFreePropagator4_weighted 8
  obtain ⟨D,hD,hHeat⟩ := compactTorusHeat4_scaled_weighted 8
  obtain ⟨B,hB,hSpatial⟩ := compactMixedDiagonalProfile4_weighted_at_scale 8 hα.le
  let C := 2*B^4*(A+2*D*(2:ℝ)^8)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro r R hr hrR markedFirst
  have hR := hr.trans_le hrR
  let s := α*R^2
  have hs : 0 < s := mul_pos hα (sq_pos_of_pos hR)
  let Z := Fin 3 → UnitTorus
  let w := uvScaledExteriorWeight (n := 3) (L := 1) R 8
  let W := uvScaledRelativeWeight (L := 1) R 8
  let G := compactDiagonalProfile4 (n := 3) 1 s
  let Q := ∫ z : Z,w z*G z
  have hQ : Q ≤ B^4 := by
    obtain ⟨_,h⟩ := hSpatial (n := 3) (L := 1) hR hs hs le_rfl le_rfl
    simpa only [Q,uvWeightedL1,w,G,compactMixedDiagonalProfile4_same,Complex.norm_real,
      Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)] using h
  have hQ₀ : 0 ≤ Q := integral_nonneg fun z => mul_nonneg
    (zero_le_one.trans (uvScaledExteriorWeight_one_le hR 8 z)) (compactDiagonalProfile4_nonneg _ _ _)
  let K := taggedFreePropagator4 1 (r^2)
  let H (d : UnitTorus) := 2*r^2*compactTorusHeat4 1 (r^2) d
  have hK : Integrable K := taggedFreePropagator4_integrable 1 (r^2)
  have hK₀ (d : UnitTorus) : 0 ≤ K d := taggedFreePropagator4_real_nonneg _ _ _
  have hKm : Measurable K := taggedFreePropagator4_measurable 1 (r^2)
  have hH₀ (d : UnitTorus) : 0 ≤ H d := mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)
  have hHc : Continuous H := continuous_const.mul (uvCompactTorusHeat4_continuous (sq_pos_of_pos hr))
  have hH : Integrable H := hHc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMassLe {F : UnitTorus → ℝ} (hF : Integrable F) (hF₀ : ∀ d, 0 ≤ F d) :
      (∫ d,W d*F d) ≤ ∫ d,uvScaledRelativeWeight r 8 d*F d := by
    refine integral_mono (integrable_weighted_markedDisplacement hR 8 hF hF₀)
      (integrable_weighted_markedDisplacement hr 8 hF hF₀) fun d => ?_
    apply mul_le_mul_of_nonneg_right _ (hF₀ d)
    unfold W uvScaledRelativeWeight
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left (div_le_div_of_nonneg_left dist_nonneg hr hrR) 1) 8
  have hKMass : (∫ d,W d*K d) ≤ A*r^2 := (hMassLe hK hK₀).trans (hFree hr)
  have hHMass : (∫ d,W d*H d) ≤ (2*D*(2:ℝ)^8)*r^2 := by
    have h := hHeat (L := 1) hr (sq_pos_of_pos hr)
    rw [Real.sqrt_sq hr.le,div_self hr.ne',show (1:ℝ)+1=2 by norm_num] at h
    refine (hMassLe hH hH₀).trans ?_
    simp only [H,mul_left_comm (uvScaledRelativeWeight r 8 _),integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  let Aμ (F : UnitTorus → ℝ) (attachLeft : Bool) : Measure Z :=
    ((volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (F d))).map
      (physicalMarkedMixedPlacement markedFirst attachLeft)
  let U (F : UnitTorus → ℝ) (attachLeft : Bool) := compactRelativeMeasureSmoothing4 1 s (Aμ F attachLeft) (fun _ => 1)
  have hUint (F : UnitTorus → ℝ) (hF : Integrable F) (hF₀ : ∀ d, 0 ≤ F d) (side : Bool) : Integrable (U F side) := by
    letI : IsFiniteMeasure (Aμ F side) := physicalMarkedMixedDensity_isFiniteMeasure F hF hF₀ markedFirst side
    exact (compactRelativeMeasureSmoothing4_continuous_constant hs (Aμ F side)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hU (F : UnitTorus → ℝ) (hF : Integrable F) (hFm : Measurable F) (hF₀ : ∀ d, 0 ≤ F d) (side : Bool) :
      scaledCumulantNorm (-2) R (U F side) ≤ R⁻¹^2*Q*(∫ d,W d*F d) := by
    have hEq (z : Z) : U F side z = ((∫ d,G (z-physicalMarkedMixedPlacement markedFirst side d)*F d : ℝ):ℂ) := by
      let ψ (p : Z) := (G (z-p) : ℂ)
      have hψ : Measurable ψ := (Complex.continuous_ofReal.measurable.comp (compactDiagonalProfile4_measurable 1 s)).comp
        (measurable_const.sub measurable_id)
      have hL : U F side z = ∫ p,ψ p ∂Aμ F side := by
        simp only [U,compactRelativeMeasureSmoothing4,ψ,G,mul_one]
        rfl
      rw [hL,← integral_complex_ofReal]
      exact (physicalMarkedMixedPlacement_integral_density F hFm hF₀ markedFirst side ψ hψ).trans
        (integral_congr_ae (.of_forall fun d => by
          change (F d:ℂ)*(G (z-physicalMarkedMixedPlacement markedFirst side d):ℂ) =
            ((G (z-physicalMarkedMixedPlacement markedFirst side d)*F d:ℝ):ℂ)
          rw [Complex.ofReal_mul,mul_comm]))
    have hNon (z : Z) : 0 ≤ ∫ d,G (z-physicalMarkedMixedPlacement markedFirst side d)*F d :=
      integral_nonneg fun d => mul_nonneg (compactDiagonalProfile4_nonneg 1 s _) (hF₀ d)
    unfold scaledCumulantNorm
    simp only [hEq,Complex.norm_real,Real.norm_of_nonneg (hNon _)]
    rw [show R^(-2:ℤ)=R⁻¹^2 by rw [zpow_neg,zpow_ofNat,inv_pow]]
    exact (mul_le_mul_of_nonneg_left (physicalMarkedTreeSmoothedPlacement_weighted hR hs 8 hF hF₀ markedFirst side)
      (sq_nonneg _)).trans_eq (by ring)
  have hOne {F : UnitTorus → ℝ} (hF : Integrable F) (hFm : Measurable F) (hF₀ : ∀ d, 0 ≤ F d) :
      scaledCumulantNorm (-2) R (U F false+U F true) ≤ 2*(R⁻¹^2*Q*(∫ d,W d*F d)) := by
    refine (scaledCumulantNorm_add_le hR (-2) (hUint F hF hF₀ false) (hUint F hF hF₀ true)).trans ?_
    exact (add_le_add (hU F hF hFm hF₀ false) (hU F hF hFm hF₀ true)).trans_eq (by ring)
  change scaledCumulantNorm (-2) R (U K false+U K true)+scaledCumulantNorm (-2) R (U H false+U H true) ≤ _
  have hK₁ := hOne hK hKm hK₀
  have hH₁ := hOne hH hHc.measurable hH₀
  have hPos (F : UnitTorus → ℝ) (hF₀ : ∀ d, 0 ≤ F d) : 0 ≤ ∫ d,W d*F d :=
    integral_nonneg fun d => mul_nonneg (zero_le_one.trans (uvScaledRelativeWeight_one_le hR 8 d)) (hF₀ d)
  calc
    _ ≤ 2*(R⁻¹^2*Q*(∫ d,W d*K d))+2*(R⁻¹^2*Q*(∫ d,W d*H d)) := add_le_add hK₁ hH₁
    _ ≤ 2*(R⁻¹^2*B^4*(A*r^2))+2*(R⁻¹^2*B^4*((2*D*(2:ℝ)^8)*r^2)) := by
      have hN := mul_le_mul_of_nonneg_left hQ (sq_nonneg R⁻¹)
      have hP : 0 ≤ R⁻¹^2*B^4 := by positivity
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hN hKMass (hPos K hK₀) hP) (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul hN hHMass (hPos H hH₀) hP) (by norm_num))
    _ = _ := by dsimp only [C]; rw [div_pow]; ring

end FixedMass
