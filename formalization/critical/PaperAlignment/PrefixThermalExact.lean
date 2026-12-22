import PaperAlignment.PrefixHeatDecay
import PaperAlignment.PrefixThermalHierarchy
import Critical.PairSourceDegree

/-! The selected time fraction in both the cumulant and the source is preserved by resmoothing. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthExactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthExactProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


def curve_σ (μ : Measure Ω) (V : Ω → UnitTorusOperator) (e : Order n) (x : ℝ) :=
  tensor_σ μ V x ∘ Segment.site e

theorem curve_exact_σ (e : Order n) (hs : Stationary_σ μ V x)
    (hl : Limited (fun _ : Fin n => V)) : Exact_σ (curve_σ μ V e) x := by
  obtain ⟨B,hB,hb⟩ := hl.size
  obtain ⟨hm,hc⟩ := physicalRelativeCumulant_measurable_bounded μ (short_time x) hB
    _ e hl.meas hb
  refine ⟨hm,hc,?_⟩
  intro y hxy
  let d := σₕ*((Real.exp y)^2-(Real.exp x)^2)
  have he : d + σₕ * radiusTime x = σₕ * radiusTime y := by unfold d radiusTime; ring
  have hd : 0 < d := by linarith only [short_mono hxy,he]
  have hh {t : ℝ} (ht : 0 < t) (ht' : t = σₕ * radiusTime y) :
      physicalRelativeCumulant μ ht (fun _ : Fin n => V) e = curve_σ μ V e y := by subst t; rfl
  rw [← hh (add_pos hd (short_time x)) he]
  exact funext (physicalRelativeCumulant_resmooth μ hd (short_time x) hB _ hl.meas hb
    e (station_σ hs))

theorem source_exact_σ (e : Order n) (h : Inputs V D a x) (hr : Preserves V)
    (hd : Preserves D) (hs : Stationary_σ μ V x) :
    Exact_σ (fun y => relativeSource_σ μ V D y e) x := by
  obtain ⟨B,hB⟩ := h.field.bound
  have hh := physicalGenerator_relative_measurable_bounded μ (short_time x) (abs_nonneg B)
    e V (connector a x) h.measurable (fun z => (hB z).trans (le_abs_self B))
  dsimp only at hh
  refine ⟨?_,?_,fun hxy => source_resmooth_σ h hr hd hs hxy e⟩
  · dsimp only; rw [relativeSource_eq_σ h μ x]; exact hh.1
  · dsimp only; rw [relativeSource_eq_σ h μ x]; exact hh.2

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
