import Critical.OriginLocalLimit
import Critical.OriginVelocityVariance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovDriveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovDriveTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}

namespace Drive
variable (d : Drive s w v)


def primary (j : ℕ) (z : ℕ → Ω) := d.trace j z 0

def velocity (j : ℕ) (S : Set (ℕ → Ω)) (z : ℕ → Ω) :=
  S.indicator (fun t => limUnder atTop (d.change j (d.trace j t))) z

theorem velocity_meas (j : ℕ) (hE : MeasurableSet E) :
    StronglyMeasurable (d.velocity j E) := by
  let F (n : ℕ) (z : ℕ → Ω) := d.change j (d.trace j z) n
  have hm (n) : StronglyMeasurable (F n) :=
    (d.change_meas j n).comp_measurable (d.trace_meas j)
  exact (StronglyMeasurable.limUnder (l:=atTop) (f:=F) hm).indicator hE

theorem velocity_eq (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k) (hE : MeasurableSet E)
    (he : E ⊆ d.home.safe j) :
    ∀ᵐ z ∂ν₀, d.velocity j E z = E.indicator (d.home.earlierJet j v) z := by
  have hh : ∀ᵐ z ∂(ν₀).restrict E,
      Tendsto (d.change j (d.trace j z)) atTop (𝓝 (d.home.earlierJet j v z)) :=
    ae_mono (Measure.restrict_mono he le_rfl) (d.limit hw hj)
  filter_upwards [ae_restrict_iff' hE |>.mp hh] with z hz
  by_cases h : z ∈ E
  · rw [velocity,indicator_of_mem h,indicator_of_mem h]
    exact (hz h).limUnder_eq
  · rw [velocity,indicator_of_not_mem h,indicator_of_not_mem h]

theorem measured (a : Contact (Tape j) β) (hE : MeasurableSet E) (f g : H) :
    Measurable (Outer.Residual.entry a (d.primary j) (d.velocity j E) f g) := by
  have hh (f : H) : Measurable (fun z => state a z f) :=
    measurable_const.sub (measurable_operator_apply_random a.G
      (fun u => a.measurable.apply_continuousLinearMap u) (a.b.meas f))
  have hs (f : H) : Measurable (fun z => state a (d.primary j z) f) :=
    (hh f).comp ((measurable_pi_apply 0).comp (d.trace_meas j))
  have hc : Continuous (fun p : Op × H => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
    ((hs f).prodMk (hc.comp_stronglyMeasurable
      ((d.velocity_meas j hE).prodMk (hs g).stronglyMeasurable)).measurable)

def sketch (a : Contact (Tape j) β) (x x' : UnitTorus) (R Q : ℝ) (f g : H)
    (u : ℕ → Tape j) : ℂ :=
  let Z := ⟪localState a (u 0) x R f, d.derivative u (localState a (u 0) x' R g)⟫_ℂ
  if ‖Z‖ ≤ Q then Z else 0

theorem sketch_meas (a : Contact (Tape j) β) (x x' : UnitTorus) (R Q : ℝ) (f g : H) :
    Measurable (d.sketch a x x' R Q f g) := by
  have hh (f : H) (x : UnitTorus) : Measurable (fun u : ℕ → Tape j =>
      localState a (u 0) x R f) := by
    have hc : Measurable (fun z => a.G z (a.b.V z f)) :=
      measurable_operator_apply_random a.G
        (fun u => a.measurable.apply_continuousLinearMap u) (a.b.meas f)
    exact measurable_const.sub ((cut_measurable x R).comp (hc.comp (measurable_pi_apply 0)))
  have he := (continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
    ((hh f x).prodMk (d.derivative_meas (hh g x')))
  exact he.ite (measurableSet_le he.norm measurable_const) measurable_const

theorem sketch_norm (a : Contact (Tape j) β) (x x' : UnitTorus) (R : ℝ)
    {Q : ℝ} (hQ : 0 ≤ Q) (f g : H) (u : ℕ → Tape j) :
    ‖d.sketch a x x' R Q f g u‖ ≤ Q := by
  unfold sketch
  dsimp only
  split
  · assumption
  · rwa [norm_zero]

end Drive
end Gauge
end Critical.Shield.Method.Vary

