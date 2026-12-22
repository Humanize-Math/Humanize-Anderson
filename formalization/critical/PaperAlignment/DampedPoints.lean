import PaperAlignment.DampedMotion
import PaperAlignment.DampedSigned

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance scalarPointsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent
namespace Shot

variable (p : s.Shot (-Critical.Budget.a*Z)) (h : s.Room w)
  {f : UnitTorusL2} {σ : ℝ} {D X : ℝ} {U : (ℕ → Ω) → Operator}
local notation "c₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace (-Critical.Budget.a*Z)
local notation "E₀" => h.safe (j₀)



theorem detector_points (hl : s.Large X Z) (hs : 0 < σ) (hdamp : (σ⁻¹)^2 ≤ X)
    (hf : ‖f‖^2 ≤ X)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hbad : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (data : MotionData s U)
    (hc : data.Read (p.detector σ f w) (p.detectorGradient h σ f))
    (hp : p.Points h v U D) (hd : 0 ≤ D) :
    |p.signedDetector h v σ f| ≤ D * Lens.Scalar.fee β σ f / (c₀).S^3 + Real.exp (-A) := by
  let d := h.jet v s.surface j₀
  let F := p.detectorJet σ f h v d
  have he := h.safe_meas p.bound
  have hg : ∀ᵐ z ∂(ν₀).restrict (E₀), h.good j₀ z :=
    (ae_restrict_mem he).mono fun _ hz => h.safe_good hz
  have hD := path_differential v hw s.surface_coupled p.bound hg
  have hF : IntegrableOn F (E₀) ν₀ :=
    ((detector_secants hl p hs hdamp hf hw hv le_rfl).slope
      (p.detector_regular f hs hw hD)).1
  have ho := hp.oscillation hw
  obtain ⟨ha,hb⟩ := hc.cancel
  apply signed_cancellation he hbad ha hb hc.integrable hc.bound hF ho.1 (c₀).positive
    (scalarFee_nonneg _ _ _) hd _ ho.2
  exact .of_forall fun z => by
    change _ * (p.detectorJet σ f h v d z + p.detectorGradient h σ f z (U z))^2 ≤ _
    rw [p.detector_pair h v d U]
    exact p.detector_energy h hs f v (d+U) z

end Shot
end Gauge
end Critical.Shield.Method.Vary
