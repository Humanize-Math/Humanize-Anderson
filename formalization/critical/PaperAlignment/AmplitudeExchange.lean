import PaperAlignment.AmplitudeLimits

/-! A single coupling for the initial tape, every comparison scale
and the actual endpoint. The zero-measure exceptions may depend on
the trial but never on the L² vector to which its derivative is applied. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeExchangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem exchange (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (π : Coupling W (rotateNoise r)) (hφ : SymmetricKernel φ) (hd : SymmetricKernel m.d.φ)
    (hg : G w.2.1 = Amplitude.principal d) (hv : v.2.1.2.2 = u₀ • Amplitude.scalarLine)
    (hs : ∀ᵐ z ∂π.law, z.2 ∈ h.safe j ↔ z.1 ∈ h.safe j)
    (ho : ∀ {w' : Input} {c : ℝ} (H : s.Room w'), G w'.2.1 = Amplitude.principal c →
      ∀ {z z'}, H.RotatedTape r z z' → ∀ f,
        s.potentialAt j w' z' (r.pull f) = r.pull (s.potentialAt j w' z f)) :
    ∀ᵐ z ∂restricted r π (h.safe j), ∀ f,
      h.tangentJet j z.2 v (r.pull f) = r.pull (h.tangentJet j z.1 v f) := by
  obtain ⟨b⟩ := drive_exists hw v
  obtain ⟨hl,hr⟩ := marginals r π (h.safe_meas hj) hs
  have ha := h.jet_limit hw hj b
  have hb : ∀ᵐ z ∂π.law, ∀ n, (b.along n).RotatedTape r z.1 z.2 :=
    ae_all_iff.mpr fun n => (b.along n).rotated_data π hφ hd
  filter_upwards [hl.quasiMeasurePreserving.ae ha,hr.quasiMeasurePreserving.ae ha,
    ae_restrict_of_ae hb,ae_restrict_of_ae (h.rotated_data π hφ hd)] with z hz hz' h₁ h₂
  apply limit_response hz hz'
  intro i f
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ho (b.along i) (scalar_comparison hg hv _) (h₁ i),ho h hg h₂,map_sub]
  rw [← Complex.coe_smul,← Complex.coe_smul,map_smul,map_sub]

end Room
end Gauge
end Critical.Shield.Method.Vary
