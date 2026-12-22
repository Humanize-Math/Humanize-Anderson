import Critical.MeterCommonSlope
import Critical.MeterTruncateNear
import Critical.ClockDiagonalSquare

/-! Regular derivative integrals at the short terminal scale admit a
common family of measurable approximants for all nearby meshes. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance regularWeightsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {x z : State} {i j : ℕ}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
open LinearFlow.Meter Tangent
variable (p : g.Shot (-N/100)) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace (-N/100))
local notation "j₀" => g.grid.firstFace (-N/100)
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)




variable (v : Input) {X : ℝ} (b : g.Large X N)

def pairedSlope (a : Input × ℝ) (z : ℕ → Ω) :=
  p.centeredProbe a.1 z * p.baseSlope v 0 a z

theorem same_pairedSlope {s : Gauge W φ m B M} (p' : s.Shot (-N/100))
    (he : ⌊A⌋₊ = ⌊M⌋₊) (hw : ∀ᶠ u in 𝓝 w, g.Room u) (hw' : ∀ᶠ u in 𝓝 w, s.Room u) :
    ∀ᶠ a in offsets w, p.pairedSlope v a = p'.pairedSlope v a := by
  filter_upwards [offsets_base.eventually (hw.and hw'),p.same_baseSlope p' he v 0 hw hw']
    with a ha hd
  change g.Room a.1 ∧ s.Room a.1 at ha
  funext z
  rw [pairedSlope,pairedSlope,hd,p.same_centered ha.1 p' ha.2 he]

include b in
theorem measured_field (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (k : Grid 4) (hk : lowProbe k) :
    Truncation.Measured ν₀ (p.baseSlope v k) w A (crudePrice m) (p.signedMode h v k) := by
  have hi := p.mode_square h b ha hw hv hk (F:=fun _ => 1) measurable_const
    (fun z => by rw [abs_one]; exact one_le_pow₀ b.account.one)
  simp only [one_mul] at hi
  exact ⟨E₀,p.actualMode h v k,⟨h.safe_meas p.bound,hs,hi.1,hi.2.1,hi.2.2,
    .of_forall (p.baseSlope_meas v k),p.baseSlope_limit h v k hw⟩,rfl⟩

include b in
theorem measured_pair (ha : N ≤ A) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hs : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) :
    Truncation.Measured ν₀ (p.pairedSlope v) w A (crudePrice m) (p.pairedMode h v) := by
  have hm (u : Input) : Measurable (p.centeredProbe u) :=
    (p.mode_meas 0 u).sub measurable_const
  have hf : ∀ z, |p.centeredProbe w z| ≤ X^8 :=
    fun z => (p.centered_bound h b z).trans (pow_le_pow_right₀ b.account.one (by decide))
  have hi := p.mode_square h b ha hw hv (k:=0) (Or.inl rfl) (hm w) hf
  refine ⟨E₀,fun z => p.centeredProbe w z*p.actualMode h v 0 z,
    ⟨h.safe_meas p.bound,hs,hi.1,hi.2.1,hi.2.2,.of_forall fun a => ?_,?_⟩,rfl⟩
  · exact (hm a.1).aestronglyMeasurable.mul (p.baseSlope_meas v 0 a)
  intro a ha'
  have ht : Tendsto (fun n => (a n).1) atTop (𝓝 w) := offsets_base.comp ha'
  filter_upwards [ae_restrict_of_ae (p.centered_limit hw ht),p.baseSlope_limit h v 0 hw a ha']
    with z hc hd
  exact hc.mul hd

end Shot
end Gauge
end Critical.Shield.Method.Vary
