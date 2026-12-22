import Critical.MeanSource
import FixedMass.PhysicalGeneratorRelativeSmoothing

/-! Transport the projected velocity to one fixed observation radius.
The smoothing time on every endpoint is exactly one sixteenth of the
square of that radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 240000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

namespace Mean

def price (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  ordinaryCumulantNorm 1 (Real.exp x) (removeCumulantDiagonal (radiusTime x/16) (first μ V x))

def pairCost (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  ordinaryCumulantNorm 2 (Real.exp x) (removeCumulantDiagonal (radiusTime x/16) (second μ V x))

def baseline (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  radiusTime x*‖physicalArityFullMass μ (peeling x) V 1‖

def due (μ : Measure Z) (V : Z → UnitTorusOperator) (x y : ℝ) :=
  let b := baseline μ V x
  let f := price μ V x
  pairCost μ V x + (b^2+b*f+(Real.exp x/Real.exp y)^2*f^2)

theorem resmooth {y : ℝ} (hxy : x < y) (hs : Stationary μ V x)
    (hl : Limited (fun _ : Fin 1 => V)) :
    first μ V y = compactRelativeSmoothing4 1
      (1/16*((Real.exp y)^2-(Real.exp x)^2)) (first μ V x) := by
  let d := 1/16*((Real.exp y)^2-(Real.exp x)^2)
  have he : d + radiusTime x/16 = radiusTime y/16 := by unfold d radiusTime; ring
  have hd : 0 < d := by linarith only [peeled_mono hxy,he]
  obtain ⟨B,hB,hb⟩ := hl.size
  have hh {t : ℝ} (ht : 0 < t) (ht' : t = radiusTime y/16) :
      physicalRelativeCumulant μ ht (fun _ : Fin 1 => V) physicalMeanEndpointOrder =
        first μ V y := by subst t; rfl
  rw [← hh (add_pos hd (peeling x)) he]
  exact funext (physicalRelativeCumulant_resmooth μ hd (peeling x) hB _ hl.meas hb
    physicalMeanEndpointOrder (station hs))

theorem upward_even (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (hs : Stationary μ V x) (ht : Stationary μ D x) (z : Fin 1 → UnitTorus) :
    meanUpwardRelativeSource (second μ V x) (joiner a x) (-z) =
      meanUpwardRelativeSource (second μ V x) (joiner a x) z := by
  have he := even hs hr h.symm
  have hk (u : Fin 1 → UnitTorus) : joiner a x ((-u) 0) = joiner a x (u 0) :=
    joiner_even _ _ _
  have hu := even ht hd (velocity_symm h) z
  rw [decompose h hr hd hs] at hu
  dsimp only at hu
  have he' := relativeKernelConvolution_even
    (relativeKernelConvolution_even (G := fun u => joiner a x (u 0)) he hk) he z
  rw [he'] at hu
  exact add_right_cancel hu

theorem at_times {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r R M D : ℝ}, 0 < r → r < R → 0 ≤ M → 0 ≤ D →
      ∀ (K : UnitTorus → ℂ), Continuous K → (∀ x, ‖K x‖ ≤ D*r⁻¹^2) →
      (∀ x, K (-x) = K x) →
      uvWeightedL1 volume (uvScaledExteriorWeight r 8)
        (fun z : Fin 1 → UnitTorus ↦ K (z 0)) ≤ D*r^2 →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      ∀ {t T : ℝ}, t = α*r^2 → T = α*R^2 → ∀ (ht : 0 < t),
      let Y := physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder
      let Z := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder
      let a := r^2*‖physicalArityFullMass P ht V 1‖
      let y := ordinaryCumulantNorm 1 r (removeCumulantDiagonal t Y)
      let z := ordinaryCumulantNorm 2 r (removeCumulantDiagonal t Z)
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      (∀ u,Y (-u) = Y u) → (∀ z, meanUpwardRelativeSource Z K (-z) = meanUpwardRelativeSource Z K z) →
      ordinaryCumulantNorm 1 R (removeCumulantDiagonal T
        (compactRelativeSmoothing4 1 (α*(R^2-r^2)) (fun w ↦ meanUpwardRelativeSource Z K w +
          relativeKernelConvolution (relativeKernelConvolution Y (fun u ↦ K (u 0))) Y w))) ≤
        C*D*(z+(a^2+a*y+(r/R)^2*y^2)) := by
  obtain ⟨C,hC,h⟩ := transport_mean_source hα
  refine ⟨C,hC,?_⟩
  rintro Ω _ P _ r R M B hr hR hM hB K hk hb he hi V hv hm _ _ rfl rfl ht
  exact h P hr hR hM hB K hk hb he hi V hv hm

theorem transport :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      x < y → Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Inputs V D a x → Preserves V → Stationary μ V x → Stationary μ D x →
      Limited (fun _ : Fin 1 => D) → price μ D y ≤ C*due μ V x y := by
  obtain ⟨C,hC,h⟩ := at_times (show 0 < (1/16:ℝ) by norm_num)
  obtain ⟨B,hB,hb⟩ := joiner_bounds
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro Z _ μ _ V D a x y G hG ha hxy hx hπ hi hr hs ht hd
  subst a
  obtain ⟨hk,hu⟩ := hb hG x hx hπ
  obtain ⟨M,hm⟩ := hi.field.bound
  have hl := h (t := radiusTime x/16) (T := radiusTime y/16) μ (Real.exp_pos _) (Real.exp_lt_exp.mpr hxy) (abs_nonneg M) hB _
    (joiner_cont _ _) hk (joiner_even _ _) hu V hi.measurable (fun z => (hm z).trans (le_abs_self _))
  have he (t : ℝ) : 1/16 * Real.exp t^2 = radiusTime t/16 := by unfold radiusTime; ring
  have hD := velocity_real hi hG rfl hr
  have hh := hl (he x).symm (he y).symm (peeling x) (station hs) (even hs hr hi.symm) (upward_even hi hr hD hs ht)
  rw [price,resmooth hxy ht hd,decompose hi hr hD hs]
  unfold due price pairCost baseline first second
  exact hh

end Mean
end Critical.Shield.Alarm.Mass.Force
