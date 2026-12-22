import Critical.TransitSweepTests
import Critical.TransitFineStages

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSweepLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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






variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ




variable {d} in
theorem SweepTrials.route {h : Regime C N θ} {hg : 0 < w.2.1.2.1}
    {hq : w.2.1.2.1^2*N ≤ 64} {a b c F : ℝ} (p : d.SweepTrials h hg hq a b c F)
    (hx : InRange q N B θ c F) (hs : d.SafeCost) (hr : ReadySwitch s) (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hm : MovingProbes m) (hu : w.2.1.2.1 ≤ 1) :
    d.RouteTrials h hg hq a b := by
  intro x X i hi H
  exact ⟨d.trial_dual h hg hq hx hs hr ha hb hm hu x i hi ((p x i hi).1),(p x i hi).2⟩

structure SweepStages (s : Gauge W φ m B A) (K₀ K₁ K₂ c : ℝ) : Prop where
  main : Slice.WarmStages s K₀ c
  first : ∀ t : Gauge W φ m.half B A, Slice.WarmStages t K₁ c
  second : ∀ t : Gauge W φ m.half.half B A, Slice.WarmStages t K₂ c

variable {d} in
theorem SweepRuns.filtered {hk : k ≤ endIndex} {K₀ K₁ K₂ c : ℝ}
    (hd : d.SweepRuns hk X J R n K₀ K₁ K₂)
    (hr : Regime C N θ) (hm : Nonempty (Gauge W φ m.half B A))
    (hs : SweepStages s K₀ K₁ K₂ c) (ha : A ≤ -w.1) (hg : ‖w.2.1.2.1‖ ≤ 1) (hu : d.UnderControl c)
    (hx : X.1 = 1) (hv : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90)) :
    d.FilteredRuns hk X J R n := by
  have hc := hu hk hlo X hx hv
  have H {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A} {K : ℝ}
      (e : d.ThermalTo hk X t R K) (hp : Prefix s t) (h : Slice.WarmStages t K c) :
      d.FilteredTo hk X t R := by
    exact (e.sensed hr hp ha hg hx hv hlo hhi hu hd.start h).filtered hx hv hlo hhi hc hd.start hp
      h.regular.decay h.regular.length h.regular.margin
  exact ⟨H hd.main (Prefix.refl s) hs.main,
    fun hn t => H (hd.first hn t) (Prefix.half s t) (hs.first t),
    fun hn t => H (hd.second hn t)
      ((Prefix.half s hm.some).trans (Prefix.half _ t)) (hs.second t)⟩
end Board
end Gauge
end Critical.Shield.Method.Vary
