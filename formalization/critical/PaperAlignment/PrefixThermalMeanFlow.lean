import PaperAlignment.PrefixThermalMeanSource
import Critical.MeanTransport

/-! Transport of the centered mean and the upward term in physical coordinates. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthMeanFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthMeanFlowProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

namespace Mean

def price_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  ordinaryCumulantNorm 1 (Real.exp x) (removeCumulantDiagonal (σₕ * radiusTime x) (first_σ μ V x))

def pairCost_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  ordinaryCumulantNorm 2 (Real.exp x) (removeCumulantDiagonal (σₕ * radiusTime x) (second_σ μ V x))

def baseline_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  radiusTime x*‖physicalArityFullMass μ (short_time x) V 1‖

def due_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x y : ℝ) :=
  let b := baseline_σ μ V x
  let f := price_σ μ V x
  pairCost_σ μ V x + (b^2+b*f+(Real.exp x/Real.exp y)^2*f^2)

theorem resmooth_σ {y : ℝ} (hxy : x < y) (hs : Stationary_σ μ V x)
    (hl : Limited (fun _ : Fin 1 => V)) :
    first_σ μ V y = compactRelativeSmoothing4 1
      (σₕ*((Real.exp y)^2-(Real.exp x)^2)) (first_σ μ V x) := by
  let d := σₕ*((Real.exp y)^2-(Real.exp x)^2)
  have he : d + σₕ * radiusTime x = σₕ * radiusTime y := by unfold d radiusTime; ring
  have hd : 0 < d := by linarith only [short_mono hxy,he]
  obtain ⟨B,hB,hb⟩ := hl.size
  have hh {t : ℝ} (ht : 0 < t) (ht' : t = σₕ * radiusTime y) :
      physicalRelativeCumulant μ ht (fun _ : Fin 1 => V) physicalMeanEndpointOrder =
        first_σ μ V y := by subst t; rfl
  rw [← hh (add_pos hd (short_time x)) he]
  exact funext (physicalRelativeCumulant_resmooth μ hd (short_time x) hB _ hl.meas hb
    physicalMeanEndpointOrder (station_σ hs))

theorem upward_even_σ (h : Inputs V D a x) (hr : Preserves V) (hd : Preserves D)
    (hs : Stationary_σ μ V x) (ht : Stationary_σ μ D x) (z : Fin 1 → UnitTorus) :
    meanUpwardRelativeSource (second_σ μ V x) (joiner_σ a x) (-z) =
      meanUpwardRelativeSource (second_σ μ V x) (joiner_σ a x) z := by
  have he := even_σ hs hr h.symm
  have hk (u : Fin 1 → UnitTorus) : joiner_σ a x ((-u) 0) = joiner_σ a x (u 0) :=
    joiner_even_σ _ _ _
  have hu := even_σ ht hd (velocity_symm h) z
  rw [decompose_σ h hr hd hs] at hu
  dsimp only at hu
  have he' := relativeKernelConvolution_even
    (relativeKernelConvolution_even (G := fun u => joiner_σ a x (u 0)) he hk) he z
  rw [he'] at hu
  exact add_right_cancel hu

theorem transport_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      x < y → Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Inputs V D a x → Preserves V → Stationary_σ μ V x → Stationary_σ μ D x →
      Limited (fun _ : Fin 1 => D) → price_σ μ D y ≤ C*due_σ μ V x y := by
  obtain ⟨C,hC,h⟩ := at_times ζ₀.pos
  obtain ⟨B,hB,hb⟩ := joiner_bounds_σ
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro Z _ μ _ V D a x y G hG ha hxy hx hπ hi hr hs ht hd
  subst a
  obtain ⟨hk,hu⟩ := hb hG x hx hπ
  obtain ⟨M,hm⟩ := hi.field.bound
  have hl := h (t := σₕ * radiusTime x) (T := σₕ * radiusTime y) μ (Real.exp_pos _) (Real.exp_lt_exp.mpr hxy) (abs_nonneg M) hB _
    (joiner_cont_σ _ _) hk (joiner_even_σ _ _) hu V hi.measurable (fun z => (hm z).trans (le_abs_self _))
  have he (t : ℝ) : σₕ * Real.exp t^2 = σₕ * radiusTime t := by unfold radiusTime; ring
  have hD := velocity_real hi hG rfl hr
  have hh := hl (he x).symm (he y).symm (short_time x) (station_σ hs) (even_σ hs hr hi.symm) (upward_even_σ hi hr hD hs ht)
  rw [price_σ,resmooth_σ hxy ht hd,decompose_σ hi hr hD hs]
  unfold due_σ price_σ pairCost_σ baseline_σ first_σ second_σ
  exact hh

end Mean
end Critical.Shield.Alarm.Mass.Force
