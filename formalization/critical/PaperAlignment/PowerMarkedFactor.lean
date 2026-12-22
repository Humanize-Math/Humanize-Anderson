import PaperAlignment.PowerMarkedTariff
import PaperAlignment.PowerMarkedRange
import PaperAlignment.PowerMarkedFeedback

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedFactorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


open Spatial.Fourth RealAxis.HeatSymbol

variable {θ κ : ℝ}

theorem paired_factor (q : Plan β) :
    ∃ b : ℝ, 0 < b ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      ∀ᶠ A in atTop, ∀ {P : ProbabilityMeasure Ω}
        {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
        {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
        Alarm.Thermal.Slender t → ∀ {κ : ℝ}, κ ≤ b → ∀ z,
        PowerArc16 (h.contact hl ht) z (A^(inputPower θ 0)) (heatConst+1) →
        PairedColumn (h.contact hl ht) z κ (Real.exp t) (gradientSize (A^θ) 1) (A^θ) := by
  obtain ⟨b,C,hb,hC,hw⟩ := marked_radial (Ω:=Ω) q
  obtain ⟨d,hd,hd'⟩ := marked_eighth (Ω:=Ω) q
  refine ⟨min (b/16) d,by positivity,?_⟩
  intro θ hθ hu
  filter_upwards [hd' hθ hu,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop C)] with A hd' hA hC'
  intro P W φ B m s w h l hl t ht hs κ hk z hz
  have hr := Real.exp_pos t
  have h₁ := hk.trans (min_le_left _ _)
  have he : inputPower θ 0 ≤ θ := by
    unfold inputPower gradientPower
    norm_num
    linarith only [hθ]
  have h₀ : A^(inputPower θ 0) ≤ (A^θ)^8 :=
    (Real.rpow_le_rpow_of_exponent_le hA he).trans
      (le_self_pow₀ (Real.one_le_rpow hA hθ.le) (by decide : (8:ℕ) ≠ 0))
  rw [← (order_power (zero_le_one.trans hA) θ 0).1]
  exact ⟨hd' h hl ht hs (hk.trans (min_le_right _ _)) z hz,
    fun x => marked_sixteen _ z x hr (h.true_arc_time hl ht) hs.1 h₀ hz,
    fun x => (hw h hl ht hs (show 16*κ ≤ b by linarith only [h₁]) z x).trans hC'⟩

structure MatchedSample (h : s.Room w) {t : ℝ} (y : MarkSite s t) (J : ℕ) (z : ℕ → Ω)
    (K γ c C ξ κ N : ℝ) : Prop where
  feedback : h.FeedbackSample y.bound (y.k+1) J z K γ c C ξ κ N
  profile : PairedColumn (h.contact y.bound y.arc) z κ (Real.exp t) (gradientSize N 1) N
  entire : ∀ (p : Atom) (u : Directions (y.k+1)),
    ‖markedJump (h.contact y.bound y.arc) z (h.jointRate (coord (y.k+1)) y.k z u) p‖ ≤
      w.2.1.2.1*(gradientSize N 1)^3*‖u‖

end Room
end Gauge
end Critical.Shield.Method.Vary

