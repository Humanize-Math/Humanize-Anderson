import PaperAlignment.PowerCrudeJoint
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance strongMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance strongMaskMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance strongMaskBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j
theorem rate_strong (hj : j < s.grid.k) (v : Input) {V : (ℕ → Ω) → Operator}
    (hm : StronglyMeasurable V) :
    StronglyMeasurable (fun z => h.maskRate j z v (V z)) := by
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hc : Continuous (m.d.sectionAt hr) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (m.d.continuous hr).comp continuous_swap
  have hi : Measurable (fun z => m.input W s.grid ⌊A⌋₊ j (restore W z)) :=
    (m.input_measurable W s.grid ⌊A⌋₊ j).comp (restore_measurable W)
  have hs : StronglyMeasurable (fun p : (ℕ → Ω) × UnitTorus =>
        h.frozenOutputRate j p.1 v (V p.1) p.2 • m.d.sectionAt hr p.2) :=
    (h.rate_joint hj v hm).stronglyMeasurable.smul
      (hc.measurable.comp measurable_snd).stronglyMeasurable
  have he : StronglyMeasurable (fun z => m.d.spread hr (h.frozenOutputRate j z v (V z))) :=
    hs.integral_prod_right'
  refine Measurable.stronglyMeasurable (measurable_field _ fun x => ?_)
  have hf : Measurable (fun z => m.d.spread hr (h.frozenOutput j z) x) := by
    simp only [frozenOutput,m.d.spread_eq]
    exact ((h.frozenNode j).smooth_measurable m.d hr x).comp (restore_measurable W)
  have hψ : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p.1 p.2) :=
    ((ψ_smooth.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  have hn := (continuous_eval_const x).measurable.comp hi
  simp only [h.rate_sensor hj]
  exact hψ.measurable.comp ((hf.add (j₀_smooth.continuous.measurable.comp hn)).prodMk
    ((continuous_eval_const x).measurable.comp he.measurable))

end Room
end Gauge
end Critical.Shield.Method.Vary
end
