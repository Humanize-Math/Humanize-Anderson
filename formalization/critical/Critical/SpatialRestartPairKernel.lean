import Critical.SpatialRestartPairSpec
import Critical.TangentFlowWarmDuo



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderPairKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance switchHeaderPairKernelProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "π₄" => Measure.prod (ν) (ν)
variable {U : Tap → Slot Ω} {V : Channels Ω} {σ N : ℝ} {k i j l a' : I}

def SpatialPair (F : Tap → Tap → ℂ) : Prop :=
  Continuous (fun z : Ends × Ends => F (sample z.1) (sample z.2)) ∧
  ∀ i j l a : I, F (tap i j) (tap l a) =
    ∫ z : Ends × Ends, phase i j z.1 * (phase l a z.2 * F (sample z.1) (sample z.2)) ∂π₄

theorem band_continuous (i j : I) : Continuous (phase i j) :=
  (Complex.continuous_conj.comp ((continuous_unitTorusOperatorModeFn i).comp continuous_fst)).mul
    ((continuous_unitTorusOperatorModeFn j).comp continuous_snd)

theorem SpatialPair.weighted {F : Tap → Tap → ℂ}
    (hc : Continuous (fun z : Ends × Ends => F (sample z.1) (sample z.2))) (i j l a : I) :
    Integrable (fun z : Ends × Ends =>
      phase i j z.1 * (phase l a z.2 * F (sample z.1) (sample z.2))) π₄ :=
  (((band_continuous i j).comp continuous_fst).mul
    (((band_continuous l a).comp continuous_snd).mul hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem Line.plain_pair [IsFiniteMeasure μ] (h : Line μ U) :
    SpatialPair (fun a b => pair μ (U a).value (U b).value) := by
  have hh (b : Tap) :
      Represent (E:=Fiber) (fun a => pair μ (U a).value (U b).value) :=
    h.top.two_rep le_top (((h.evaluate b).bounded).mono_exponent
      (show (1:ℝ≥0∞) ≤ ∞ from le_top))
  have hl : KernelRow (E:=Fiber) μ 1 (fun a => (U a).value) := by
    obtain ⟨f,hf,he⟩ := h.top
    exact ⟨f,hf.mono_exponent le_top,he⟩
  have hc := continuous_cov hl h.top
  refine ⟨hc,fun i j l a => ?_⟩
  dsimp only
  rw [integral_prod _ (SpatialPair.weighted
    (F:=fun a b => pair μ (U a).value (U b).value) hc i j l a),
    (hh (tap l a)).read i j]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [pair_swap μ,(hh (sample x)).read l a,← integral_const_mul]
  simp only [pair_swap μ (U (sample _)).value (U (sample x)).value]

theorem Line.variational_pair [IsFiniteMeasure μ] (h : Line μ U) :
    SpatialPair (fun a b => d2 μ (U a) (U b)) :=
  ⟨continuous_duo h h,line_duo h h⟩

end Warm
end Critical.Tangent.Cubic

