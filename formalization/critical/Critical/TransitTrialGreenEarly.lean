import Critical.TransitArcGreenHigh
import Critical.AnnulusBallZero
import Critical.TransitArcGreenRisk
import Critical.TransitTrialGreenInitial
import Critical.TransitArcGreenOpening
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialGreenEarlyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Even.Pieces
variable {n D : ℕ}

open Shot.Backheat Room Alarm.OffBall.Source
local notation "pair" => ((ℕ → Ω) × (ℕ → Ω))
local notation "site₀" => d.site (j:=j)


variable {D₁ : ℝ}
open Critical.Collar.Profile (layouts)

theorem trial_early_observed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (o : ℕ) (θ M : ℝ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
    ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
        |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ x : TangentV,
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      let X := Tangent.Match.trial a b p.g x
      let H := d.request p z.size x X j
      (Tangent.Radii.radius N A θ j)^2 ≤ A^o*s.startTime →
      (∀ p : PT, Bound (d.pointLaw (j+1)) 128
        (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p)
        (N^(1/100:ℝ)*H)) →
      (∀ p : PT, eLpNorm (d.transferJump hj X p) 128 (d.pointLaw (j+1)) ≤
        ENNReal.ofReal (N^(-1/5:ℝ)*H/2)) → d.GreenObserved X j H := by
  obtain ⟨D,h₀'⟩ := trial_early_entry W φ m hB hp (o+2) θ M
  obtain ⟨A₀,he⟩ := eventually_atTop.1 h₀'
  filter_upwards [early_risk D,eventually_ge_atTop A₀,eventually_ge_atTop (2:ℝ)]
    with N hr ha hn
  intro A C J s w d hw j hj hu hs hc h hg hq a b ha' hb x z p X H hτ hprev hJ hfail
  letI : IsFiniteMeasure (d.pointLaw (j+1)) := by unfold pointLaw; infer_instance
  have hH : 0 ≤ H := request_pos (d:=d) p
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hj.le
  have hn' := zero_lt_one.trans d.fit.positive
  have hboth (p : PT) :
      Bound (d.pointLaw (j+1)) 256
        (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p) (A^D*H) ∧
      Bound (d.pointLaw (j+1)) 256 (d.sampleEntry (j:=j+1) hj X p) (A^D*H) := by
    obtain ⟨hl,hu'⟩ := d.opening_window hj hu hτ
    have hd₁ := he A (ha.trans d.fit.low) d hw hj (Nat.le_succ j) le_rfl hl hs hc h hg hq ha' hb x
    have hd₂ := he A (ha.trans d.fit.low) d hw hj (le_refl (j+1)) (Nat.le_succ j) hu' hs hc h hg hq ha' hb x
    refine ⟨(hd₁ p).bound (hprev p).measured,Capped.bound ?_ (d.entry_meas hj X p)⟩
    have hq : d.sampleEntry (j:=j+1) hj X p =
        fun z => Reading.report (d.site (j:=j+1) hj).positive
          (d.current (j:=j+1) (k:=j+1) hj hj X z) p := funext (d.sample_eq hj X p)
    rw [hq]
    exact hd₂ p
  refine d.green_from_rows h (fun _ => hprev) ?_
  intro _ p ν
  have hm : (d.pointLaw (j+1)).real (d.greenFailure hj (greenChoice q).κ p) ≤
      Real.exp (-256*(((D+32:ℕ):ℝ)*Real.log A)) :=
    (ENNReal.toReal_mono (measure_ne_top (Seed.product P : Measure (ℕ → Ω)) _)
      ((Measure.restrict_le_self : d.pointLaw (j+1) ≤ (Seed.product P : Measure (ℕ → Ω))) _)).trans ((hfail hj p).trans (hr d.fit))
  refine ⟨?_,?_,?_⟩
  · intro x
    have hh := early_shorten hn d.fit.low hH (hboth x).1 hm
    exact hh.mono (by linarith only [hh.pos])
  · exact (early_shorten hn d.fit.low hH (hboth p).2 hm).capped
  · have hj' : Bound (d.pointLaw (j+1)) 128 (d.transferJump hj X p) (N^(-1/5:ℝ)*H/2) :=
      ⟨by positivity,d.jump_meas hj h X p,by simpa only [Nat.cast_ofNat] using hJ p⟩
    exact hj'.capped.mono_measure Measure.restrict_le_self

end Board
end Gauge
end Critical.Shield.Method.Vary
