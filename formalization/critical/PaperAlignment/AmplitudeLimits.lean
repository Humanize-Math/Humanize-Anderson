import PaperAlignment.AmplitudeTape
import PaperAlignment.AmplitudeRestricted
import PaperAlignment.AmplitudeChart
import Critical.PivotParameter
import Critical.OriginLocalDrive

/-! Tangents are recovered from ordinary affine comparisons. For a
scalar input the entire comparison line has scalar principal matrix,
so only the symmetry of the undifferentiated replay is needed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeLimitsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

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
open Critical.Amplitude FreeSum Pulse
variable {r : Axes} {z z' : ℕ → Ω}

variable {v : Input} {d u₀ : ℝ}

theorem scalar_comparison (hg : G w.2.1 = Amplitude.principal d)
    (hv : v.2.1.2.2 = u₀ • Amplitude.scalarLine) (t : ℝ) :
    G (w+t • v).2.1 = Amplitude.principal (d+t*u₀) := by
  ext i l
  have he := congrFun (congrFun hg i) l
  have ha := congrFun (congrFun (Amplitude.state_matrix 0 0 2) i) l
  change (1:KineticMatrix) i l + w.2.1.2.2 (index i l) = _ at he
  change (1:KineticMatrix) i l + ((2-1:ℝ) • Amplitude.scalarLine) (index i l) = _ at ha
  change (1:KineticMatrix) i l + (w.2.1.2.2 + t • v.2.1.2.2) (index i l) = _
  rw [hv]
  simp only [Amplitude.principal,Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  linear_combination he + t*u₀*ha

theorem limit_response {X Y : ℕ → UnitTorusOperator} {S T : UnitTorusOperator}
    (hx : Tendsto X atTop (𝓝 S)) (hy : Tendsto Y atTop (𝓝 T))
    (hh : ∀ i f, Y i (r.pull f) = r.pull (X i f)) (f : UnitTorusL2) :
    T (r.pull f) = r.pull (S f) := by
  have h₁ := (ContinuousLinearMap.apply ℂ UnitTorusL2 (r.pull f)).continuous.continuousAt.tendsto.comp hy
  have h₂ := r.pull.continuous.continuousAt.tendsto.comp
    ((ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.continuousAt.tendsto.comp hx)
  exact tendsto_nhds_unique (h₁.congr (fun i => hh i f)) h₂

theorem jet_limit (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (b : Drive s w v) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe j), Tendsto (fun n => (b.step n)⁻¹ •
      (s.potentialAt j (w+b.step n • v) z - s.potentialAt j w z))
      atTop (𝓝 (h.tangentJet j z v)) := by
  have hl := path_differential v hw s.surface_coupled hj
    ((ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz)
  filter_upwards [hl _ b.tends,h.tangentJet_eq hw hj v] with z hz ht
  rw [ht]
  exact hz

end Room
end Gauge
end Critical.Shield.Method.Vary
