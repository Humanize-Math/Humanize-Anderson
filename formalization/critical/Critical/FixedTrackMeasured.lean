import Critical.FixedTrackSequential
import Critical.MeterCommonSlope
import Critical.TransitFreezeSigned
import Critical.MeterFatou

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedTrackMeasuredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 205000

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

open Lens.FixedTrack



namespace Shot
variable (p : s.Shot (-Critical.Budget.a*Z)) (h : s.Room w)
  {f : Fourier → ℝ} {X : ℝ}
local notation "j₀" => s.grid.firstFace (-Critical.Budget.a*Z)
local notation "E₀" => h.safe (j₀)
local notation "τ₀" => Lens.dampRate Z

theorem measured_still (hl : s.Large X Z) (hf : Controlled Z f)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hv : ‖v‖ ≤ Real.exp (8*A))
    (hbad : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) :
    Truncation.Measured ν₀ (change (p.stillObserved τ₀ f) v) w A (crudePrice m)
      (p.signedStill h v f) := by
  let d := h.jet v s.surface j₀
  let F := p.stillJet τ₀ f h v d
  have he := h.safe_meas p.bound
  have hg : ∀ᵐ z ∂(ν₀).restrict (E₀), h.good j₀ z :=
    (ae_restrict_mem he).mono fun _ hz => h.safe_good hz
  have hD := path_differential v hw s.surface_coupled p.bound hg
  have hr := p.regular_still (σ := τ₀) (Real.exp_pos _) hf hw hD
  have hi := (still_secants hl p hf hw hv le_rfl).slope hr
  refine ⟨E₀,F,⟨he,hbad,hi.1,hi.2.1,hi.2.2,.of_forall fun x => ?_,hr⟩,rfl⟩
  exact (((p.integrable_still τ₀ hf (x.1+x.2 • v)).sub
    (p.integrable_still τ₀ hf x.1)).div_const _).aestronglyMeasurable

theorem same_still {g : Gauge W φ m B A} (p' : g.Shot (-Critical.Budget.a*Z))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hw' : ∀ᶠ u in 𝓝 w, g.Room u)
    (v : Input) (f : Fourier → ℝ) :
    ∀ᶠ a in offsets w, change (p.stillObserved τ₀ f) v a =
      change (p'.stillObserved τ₀ f) v a := by
  filter_upwards [offsets_base.eventually (hw.and hw'),(offsets_move v).eventually (hw.and hw')]
    with a ha hb
  have ht : 0 < Lens.dampRate Z := Real.exp_pos _
  change s.Room a.1 ∧ g.Room a.1 at ha
  change s.Room (a.1 + a.2 • v) ∧ g.Room (a.1 + a.2 • v) at hb
  funext z
  rw [change,change,p.pinned_eq ht hb.1,p'.pinned_eq ht hb.2,
    p.pinned_eq ht ha.1,p'.pinned_eq ht ha.2,
    p.same_contact hb.1 p' hb.2 rfl,p.same_contact ha.1 p' ha.2 rfl]

end Shot
end Gauge
end Critical.Shield.Method.Vary
