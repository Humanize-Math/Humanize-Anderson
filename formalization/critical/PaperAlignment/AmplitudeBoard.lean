import PaperAlignment.AmplitudeColumns
import PaperAlignment.AmplitudeShot
import PaperAlignment.AmplitudeScale

/-! The three scalar conditions are imposed on the same board and
the same physical measurements as the block estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Critical.Amplitude (axisRead scalarLine threeRows LastAxis)

open TwoLoop.Return.Difference
namespace Gauge.Board
variable (b₀ : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ
local notation "V₀" => Tangent.Match.Velocity MatrixData


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem mean_even (X : V₀) (i : ℕ) (k : Grid 4) :
    b₀.meanField i X (-k) = b₀.meanField i X k := Fourth.even_neg _ _

theorem axis_scalar_reading (X : V₀) (i : ℕ) (hi : i ≤ endIndex) :
    axisRead (b₀.physicalReadings.z i X) =
    (b₀.meanField i X 0 - b₀.meanField i X (axis 0)) / unit := by
  rw [b₀.reading_matrix i hi]
  exact Amplitude.axis_read (b₀.mean_even X i)

theorem scalar_remainder (hN : 10000*Amplitude.mixedCost ≤ N) (hp : w ∈ Plate β J A)
    (X : V₀) (hs : Amplitude.AxisSymmetry (b₀.meanField endIndex X))
    (hz : axisRead (b₀.physicalReadings.z endIndex X) = 0) :
    ‖b₀.physicalReadings.z endIndex X‖ ≤ w.2.1.2.1 * b₀.physicalReadings.F endIndex X := by
  have ht := sq_pos_of_pos (b₀.fit.pos (le_refl endIndex))
  have hv := b₀.valid_mean X endIndex le_rfl
  obtain ⟨hl,hu⟩ := b₀.small_mixed hN hp
  rw [b₀.reading_matrix _ le_rfl] at hz ⊢
  rw [b₀.reading_fourth]
  exact Amplitude.projected_estimate (b₀.mean_even X endIndex) hs hz
    ((Fourth.Thermal.cut_bounds _ ht.le).2.trans hl) ht hv hu

theorem scalar_active {f : ℕ} {len : ℕ → ℕ} (h : Regime C N θ)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (hN : 10000*Amplitude.mixedCost ≤ N) (h₁ : 1 ≤ C)
    (hp : w ∈ Plate β J A) (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hi : FirstRoots W φ m B J R N C b₀.small)
    (hu : FlightRates W φ m B J R N C)
    (he : SlopeReady W φ m B J R N C b₀.small)
    (G : Trajectory.DirectionTest) (hl : b₀.TestedLedger G h hg hq n J R f len)
    (hs : Amplitude.FourChecks (b₀.meanField endIndex)) :
    ∃ (u : ℝ) (v : State), v.2.2 = (-u) • scalarLine ∧
      Shooting.Decays N A θ C w.2.1.2.1 (leading w.2.1)
        (Shooting.axisRows b₀.physicalReadings) v := by
  let e := b₀.price b₀.cumulant b₀.fourth
  obtain ⟨a,b,hf,hb,hx,hx'⟩ := hi s b₀.room hp hy h b₀.fit hg hq e
  obtain ⟨hv,hy'⟩ := hu b₀ hp hy hg
  have hh := he s b₀.room hp hy h b₀.fit hg hq e a b hf hb (hy' a b hb hf.slope)
  obtain ⟨hl,_⟩ := hl a b hf hb hx hx'
  have ht := Passes.iteration h hg hq h₁ (fun X => b₀.valid_mean X 0 (Nat.zero_le _)) hv hl.passes
  have hd' := (leading_le hp.2.2 (by linarith only [b₀.small])
    (s.pos.trans_le (Plate.limits hp s.pos.le).1)).2.trans h₁
  apply Shooting.axis_decay h b₀.fit hg hq hd' hf hh ht
  intro l x hz
  let X := Tangent.Match.trial a b w.2.1.2.1 (l,Amplitude.insert x)
  exact b₀.scalar_remainder hN hp X
    (hs.all l (l*a+x.1) (l*b+w.2.1.2.1*x.2.1) x.2.2) hz

#print axioms scalar_active
end Gauge.Board
end Critical.Shield.Method.Vary
