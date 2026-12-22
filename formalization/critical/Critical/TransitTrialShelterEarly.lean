import Critical.TransitTrialGreenInitial
import Critical.TransitArcGreenOpening
import Critical.TransitArcGreenHigh
import Critical.TransitArcGreenShelterPrice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTrialShelterEarlyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


theorem trial_early_measure (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (o : ℕ) (θ M : ℝ) :
    ∀ᶠ A in atTop, ∀ {N C J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
    ∀ {j : ℕ} (hj : j+1 < Tangent.Radii.count N A θ),
      (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
        |b| ≤ (2+C)*(w.2.1.2.1^2)^2 → ∀ x : TangentV,
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      let X := Tangent.Match.trial a b p.g x
      let H := d.request p z.size x X j
      ((Tangent.Radii.radius N A θ j)^2 ≤ A^o*s.startTime ∨
        (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0 ∧ d.Retention)) →
      ∀ μ ≤ d.pointLaw (j+1), μ.real Set.univ ≤ Real.exp (-A/80) →
      ∀ p : PT, Capped μ 128 (d.sampleEntry (j:=j+1) hj.le X p) ((A^32)⁻¹*H) := by
  obtain ⟨D,h₀'⟩ := trial_early_entry W φ m hB hp (o+2) θ M
  filter_upwards [h₀',shelter_cut_price D] with A he hcut
  intro N C J s w d hw j hj hu hs hc h hg hq a b ha hb x e p₀ X H hτ μ hμ hsize p
  have hH : 0 ≤ H := d.request_pos p₀
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X (Nat.le_of_succ_le hj.le)
  letI : IsFiniteMeasure (d.pointLaw (j+1)) := by unfold pointLaw; infer_instance
  refine (relay_curtail (A:=A) ?_ hμ hsize).mono (hcut hH)
  rcases hτ with hτ|⟨hzero,hret⟩
  · have hb' := (d.opening_window hj.le hu hτ).2
    have hh := he d hw hj.le (le_refl (j+1)) (Nat.le_succ j) hb' hs hc h hg hq ha hb x p
    have hq : d.sampleEntry (j:=j+1) hj.le X p =
        fun z => Reading.report (d.site (j:=j+1) hj.le).positive
          (d.current (j:=j+1) (k:=j+1) hj.le hj.le X z) p := funext (d.sample_eq hj.le X p)
    rw [hq]
    exact hh
  have hr₀ := d.green_pair_high hj.le h hret (d.inert hzero (H:=0) le_rfl)
    (by rw [hzero,norm_zero,mul_zero]) p
  refine hr₀.2.capped.mono ?_
  have ha' := s.pos
  rw [mul_zero]
  positivity

end Board
end Gauge
end Critical.Shield.Method.Vary
