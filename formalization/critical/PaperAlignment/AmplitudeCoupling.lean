import PaperAlignment.AmplitudeSafe
import PaperAlignment.AmplitudeSandwich
import PaperAlignment.AmplitudeLaw

/-! The two marginals agree on the entire safe event, with no
conditional invariance postulated on the auxiliary fields. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeCouplingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Critical.Amplitude FreeSum Pulse
namespace Shot
variable (p : s.Shot y) (h : s.Room w) {σ d u₀ : ℝ} {X : Tangent.Match.Velocity Lifts.MatrixData}
local notation "k₀" => s.grid.firstFace y

variable [TopologicalSpace.SeparableSpace RealTorusL2] [StandardBorelSpace Ω] [Nonempty Ω]

theorem coupled_response (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hφ : SymmetricKernel φ)
    (hm : SymmetricProbes m) (hd : SymmetricKernel m.d.φ)
    (hg : G w.2.1 = Amplitude.principal d) (hx : X.2.2.2 = u₀ • scalarLine) :
    RotationLaw ((ν₀).restrict (h.safe (k₀))) (fun z => p.forwardMap h σ z X) := by
  have he (r : Axes) (π : Coupling W (rotateNoise r)) :
      ∀ᵐ z ∂π.law, z.2 ∈ h.safe (k₀) ↔ z.1 ∈ h.safe (k₀) :=
    (h.rotated_data π hφ hd).mono fun _ hz => hz.safe hm hd hg _
  apply rotation_of_couplings (W:=W) (h.safe_meas p.bound) he
  intro r π
  let v := forward σ w.2.1.2.1 X
  have hv : v.2.1.2.2 = u₀ • scalarLine := hx
  have ht := h.exchange hw p.bound π hφ hd hg hv (he r π)
    (fun _ HG _ _ H => H.potential hm hd HG _)
  filter_upwards [ht,ae_restrict_of_ae (h.rotated_data π hφ hd)] with z hz ht
  intro f
  exact (sandwich_rotation (h.contact p.bound p.arc) v.2.1 hv
    (ht.inverse hm hd hg p.bound p.arc) hz f).symm

end Shot
namespace Board
variable [TopologicalSpace.SeparableSpace RealTorusL2] [StandardBorelSpace Ω] [Nonempty Ω]
variable (b₀ : Board s w N θ M) {d : ℝ}

theorem verified_columns (hφ : SymmetricKernel φ) (hm : SymmetricProbes m)
    (hd : SymmetricKernel m.d.φ) (hg : G w.2.1 = Amplitude.principal d) :
    FourChecks (b₀.meanField (Tangent.Radii.count N A θ)) := by
  apply b₀.rotations hg
  all_goals unfold Rotating
  · exact Shot.coupled_response _ _ b₀.room hφ hm hd hg (u₀:=0) (zero_smul _ _).symm
  · exact Shot.coupled_response _ _ b₀.room hφ hm hd hg (u₀:=0) (zero_smul _ _).symm
  · exact Shot.coupled_response _ _ b₀.room hφ hm hd hg (u₀:=0) (zero_smul _ _).symm
  · exact Shot.coupled_response _ _ b₀.room hφ hm hd hg (u₀:=1) (one_smul _ _).symm

#print axioms verified_columns
end Board
end Gauge
end Critical.Shield.Method.Vary
