import FixedMass.PhysicalMarkedMixedTree
import FixedMass.LogScaleFlow
import PAM4D.TaggedRawProfileDerivative

/-! Differentiating the marked free tree at fixed observation heat
replaces its integrated free propagator by the actual heat insertion. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedMixedRawDerivative (τ : ℝ) (markedFirst attachLeft : Bool) :
    Measure (Fin 3 → UnitTorus) :=
  ((volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (2*τ*compactTorusHeat4 1 τ d))).map
    (physicalMarkedMixedPlacement markedFirst attachLeft)

theorem physicalMarkedMixedPlacement_integral_density
    (k : UnitTorus → ℝ) (hk : Measurable k) (hk₀ : ∀ d, 0 ≤ k d) (markedFirst attachLeft : Bool)
    (ψ : (Fin 3 → UnitTorus) → ℂ) (hψ : Measurable ψ) :
    (∫ z,ψ z ∂((volume : Measure UnitTorus).withDensity (fun d => ENNReal.ofReal (k d))).map
      (physicalMarkedMixedPlacement markedFirst attachLeft)) =
      ∫ d,(k d : ℂ)*ψ (physicalMarkedMixedPlacement markedFirst attachLeft d) := by
  rw [integral_map (measurable_physicalMarkedMixedPlacement markedFirst attachLeft).aemeasurable hψ.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hk₀ _),Complex.real_smul]

theorem physicalMarkedMixedRaw_test (τ : ℝ) (markedFirst attachLeft : Bool)
    {ψ : (Fin 3 → UnitTorus) → ℂ} (hψ : Measurable ψ) :
    (∫ z,ψ z ∂physicalMarkedMixedRaw τ markedFirst attachLeft) =
      ∫ d, angledHeatPath4 1 1 0 τ d*ψ (physicalMarkedMixedPlacement markedFirst attachLeft d) := by
  unfold physicalMarkedMixedRaw
  rw [physicalMarkedMixedPlacement_integral_density _ (taggedFreePropagator4_measurable 1 τ)
    (taggedFreePropagator4_real_nonneg 1 τ) _ _ _ hψ]
  apply integral_congr_ae
  refine .of_forall fun d => ?_
  change (taggedFreePropagator4 1 τ d : ℂ)*ψ _ = angledHeatPath4 1 1 0 τ d*ψ _
  rw [angledHeatPath4_one]
  have h : (taggedFreePropagator4 1 τ d : ℂ) = heatPath4 1 0 τ d := by
    simp [taggedFreePropagator4,heatPath4,heatPathIntegrand4,integral_complex_ofReal]
  change (taggedFreePropagator4 1 τ d : ℂ)*_ = _
  rw [h]

theorem physicalMarkedMixedRawDerivative_test {τ : ℝ} (hτ : 0 < τ) (markedFirst attachLeft : Bool)
    {ψ : (Fin 3 → UnitTorus) → ℂ} (hψ : Measurable ψ) :
    (∫ z,ψ z ∂physicalMarkedMixedRawDerivative τ markedFirst attachLeft) =
      (2*τ) • (∫ d,angledHeatPathIntegrand4 1 1 0 τ d*ψ (physicalMarkedMixedPlacement markedFirst attachLeft d)) := by
  unfold physicalMarkedMixedRawDerivative
  have hk : Measurable (fun d : UnitTorus => 2*τ*compactTorusHeat4 1 τ d) :=
    (compactTorusHeat4_measurable 1 τ).const_mul _
  have hk₀ (d : UnitTorus) : 0 ≤ 2*τ*compactTorusHeat4 1 τ d :=
    mul_nonneg (by positivity) (periodHeat4Real_nonneg _ _ _)
  rw [physicalMarkedMixedPlacement_integral_density _ hk hk₀ _ _ _ hψ,← integral_smul]
  apply integral_congr_ae
  refine .of_forall fun d => ?_
  change ((2*τ*compactTorusHeat4 1 τ d:ℝ):ℂ)*ψ _ = (2*τ) • (angledHeatPathIntegrand4 1 1 0 τ d*ψ _)
  unfold angledHeatPathIntegrand4
  rw [angledTorusHeat4_one 1 hτ]
  simp only [zero_mul,neg_zero,Complex.exp_zero,mul_one,one_mul,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem physicalMarkedMixedRaw_test_hasDerivAt {r₀ : ℝ} (hr₀ : 0 < r₀) (s : ℝ)
    (markedFirst attachLeft : Bool) (ψ : (Fin 3 → UnitTorus) → ℂ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ z, ‖ψ z‖ ≤ B) :
    HasDerivAt (fun v => ∫ z,ψ z ∂physicalMarkedMixedRaw (cutoffTime r₀ v) markedFirst attachLeft)
      (∫ z,ψ z ∂physicalMarkedMixedRawDerivative (cutoffTime r₀ s) markedFirst attachLeft) s := by
  have hs := cutoffTime_pos hr₀ s
  let φ (d : UnitTorus) := ψ (physicalMarkedMixedPlacement markedFirst attachLeft d)
  have hφ : Measurable φ := hψ.comp (measurable_physicalMarkedMixedPlacement markedFirst attachLeft)
  have hpath := angledHeatPath_test_hasDerivAt 1 (u := 1) (by simp) (by simp) 0 hs φ hφ
    (fun d => hB (physicalMarkedMixedPlacement markedFirst attachLeft d))
  have h := hpath.scomp s (hasDerivAt_cutoffTime r₀ s)
  rw [physicalMarkedMixedRawDerivative_test hs markedFirst attachLeft hψ]
  have hFun : (fun v => ∫ z,ψ z ∂physicalMarkedMixedRaw (cutoffTime r₀ v) markedFirst attachLeft) =
      (fun τ => ∫ d,angledHeatPath4 1 1 0 τ d*φ d) ∘ cutoffTime r₀ :=
    funext fun v => physicalMarkedMixedRaw_test (cutoffTime r₀ v) markedFirst attachLeft hψ
  rw [hFun]
  exact h

def physicalMarkedMixedTreeFixedHeat (markedFirst : Bool) (t τ : ℝ) (z : Fin 3 → UnitTorus) : ℂ :=
  compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRaw τ markedFirst false) (fun _ => 1) z+
    compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRaw τ markedFirst true) (fun _ => 1) z

def physicalMarkedMixedTreeFixedHeatDerivative (markedFirst : Bool) (t τ : ℝ) (z : Fin 3 → UnitTorus) : ℂ :=
  compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRawDerivative τ markedFirst false) (fun _ => 1) z+
    compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRawDerivative τ markedFirst true) (fun _ => 1) z

theorem physicalMarkedMixedTreeFixedHeat_hasDerivAt {r₀ t : ℝ} (hr₀ : 0 < r₀) (ht : 0 < t)
    (s : ℝ) (markedFirst : Bool) (z : Fin 3 → UnitTorus) :
    HasDerivAt (fun v => physicalMarkedMixedTreeFixedHeat markedFirst t (cutoffTime r₀ v) z)
      (physicalMarkedMixedTreeFixedHeatDerivative markedFirst t (cutoffTime r₀ s) z) s := by
  let ψ (w : Fin 3 → UnitTorus) := (compactDiagonalProfile4 1 t (z-w) : ℂ)
  have hψ : Measurable ψ := (Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable 1 t)).comp (measurable_const.sub measurable_id)
  obtain ⟨B,hB⟩ := compactDiagonalProfile4_bounded (n := 3) 1 ht
  have hΨ (w : Fin 3 → UnitTorus) : ‖ψ w‖ ≤ B := hB (z-w)
  have h (b : Bool) := physicalMarkedMixedRaw_test_hasDerivAt hr₀ s markedFirst b ψ hψ hΨ
  simpa only [physicalMarkedMixedTreeFixedHeat,physicalMarkedMixedTreeFixedHeatDerivative,
    compactRelativeMeasureSmoothing4,smul_eq_mul,mul_one,ψ] using (h false).add (h true)

theorem physicalMarkedMixedTreeFixedHeat_subtraction {r₀ t : ℝ} (hr₀ : 0 < r₀) (ht : 0 < t)
    (s : ℝ) (markedFirst : Bool) (z : Fin 3 → UnitTorus) (m : ℝ)
    {b j F : ℝ → ℂ} {db dj other : ℂ} (hb : HasDerivAt b db s) (hj : HasDerivAt j dj s)
    (hF : HasDerivAt F (other+(Real.exp (-(m*cutoffTime r₀ s)) : ℂ)*(b s*j s)*
      physicalMarkedMixedTreeFixedHeatDerivative markedFirst t (cutoffTime r₀ s) z) s) :
    HasDerivAt (fun v => F v-b v*j v*physicalMarkedMixedTreeFixedHeat markedFirst t (cutoffTime r₀ v) z)
      (other+((Real.exp (-(m*cutoffTime r₀ s)) : ℂ)-1)*(b s*j s)*
        physicalMarkedMixedTreeFixedHeatDerivative markedFirst t (cutoffTime r₀ s) z-
        (db*j s+b s*dj)*physicalMarkedMixedTreeFixedHeat markedFirst t (cutoffTime r₀ s) z) s := by
  have h := hF.sub ((hb.mul hj).mul (physicalMarkedMixedTreeFixedHeat_hasDerivAt hr₀ ht s markedFirst z))
  convert h using 1
  ring

end FixedMass
