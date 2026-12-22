import Critical.MeterSensorWindow
import Critical.TangentThermalPredefect
import Critical.TangentThermalDelivery

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorPairingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

/-- The compensated response before applying the safety indicator. -/
def liveResponse (X : TangentV) {j : ℕ} (hj : j ≤ endIndex)
    {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends) (z : ℕ → Ω) :=
  let v := forward (r₀) w.2.1.2.1 X
  let a := (h₀).contact hl ht;
  -⟪a.G z (Shot.markedSource a p.1),
    (Shot.markedLeg a z v.2.1 (d.supplied X hj l z)) (Shot.markedSource a p.2)⟫_ℂ

theorem tested_live (X : TangentV) {i : ℕ} (hi : i ≤ endIndex)
    {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends) :
    d.testedMark X hi hl ht p = ((h₀).safe l).indicator (d.liveResponse X hi hl ht p) :=
  rfl

def PairedTests (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, JointWindow W ((h₀).safe l) (d.liveResponse X (lagged hj) h₁ hx p)
        p N θ c d' (radiusTime b) (insertionRate N*g^2*H/(radiusTime b)^3/4)

variable {d} {c F γ : ℝ} {i l : ℕ} {t : ℝ}

theorem Travelled.tested_measurable (hw : d.Travelled) (X : TangentV) (hi : i ≤ endIndex)
    (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) :
    AEStronglyMeasurable (d.testedMark X hi hl ht p) (ν₀) := by
  let U := (d.motion hi X).response l
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  let v := forward (r₀) w.2.1.2.1 X
  let Z := (h₀).adjustedForm U a hl ht v
  obtain ⟨q,hq,_⟩ := hw hi X hl ht
  have hf := (h₀).form_calibrated U a d.room hl ht v (Cubic.Warm.sample p)
  have he : AEStronglyMeasurable (Z (Cubic.Warm.sample p)).tangent (ν₀) :=
    (hf.correct hq).1.finite.aestronglyMeasurable
  have hh : d.testedMark X hi hl ht p =
      ((h₀).safe l).indicator (Z (Cubic.Warm.sample p)).tangent := by
    funext z
    by_cases hz : z ∈ (h₀).safe l
    · simp only [testedMark,Shot.keptMark,Set.indicator_of_mem hz]
      unfold Z Room.adjustedForm
      rw [Shot.adjusted_read _ _ _ _ _ _ _ _ _ hz]
    simp only [testedMark,Shot.keptMark,Set.indicator_of_not_mem hz]
  rw [hh]
  exact he.indicator ((h₀).safe_meas hl)

theorem PairedTests.localTests {hj : j < endIndex}
    (h : d.PairedTests X hj w.2.1.2.1 H c F)
    (hs : d.SafeCost) (hp : w ∈ Plate β J A) (hr : ReadySwitch s)
    (hw : d.Travelled) (hsc : d.Scalable X H (2*historyExponent m+60))
    (hβ : 1/β ≤ Real.exp A)
    (hf : ∀ {l} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l), t ≤ -A/100 →
      (h₀).Port hl ht γ)
    (hc : 32*(historyExponent m+512) ≤ crudePrice m + 2)
    (hH : 0 ≤ H) : d.LocalTests X hj w.2.1.2.1 H c F := by
  intro l hl t hx h₂ h₁ p
  have he : (ν₀).real ((h₀).safe l)ᶜ ≤ Real.exp (-(32*(historyExponent m+512))*A) := by
    refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr
      (Shot.later_safe (h₀) hl.2))) ?_
    exact (hs _ hj).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc) s.pos.le))
  obtain ⟨_,_,hg,_⟩ := Room.unmarked_strength hp (d.fit.positive.le.trans d.fit.low)
  have hu : radiusTime t ≤ 1 := by
    have hu := (h₀).observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  have hb : t ≤ -A/100 := le_trans h₂.2 (by linarith only [d.radius_upper hj])
  have hm := hw.tested_measurable X (lagged hj) h₁ hx p
  have hv := hsc.slot_estimate (lagged hj) h₁ hx hr hβ (hf h₁ hx hb) p
  rw [d.tested_live] at hm hv ⊢
  exact (h l hl t hx h₂ p).localize ((h₀).safe_meas h₁) hm hv he
    (historyExponent_nonneg m) d.fit.positive.le d.fit.low hg (Alarm.Mass.pos t) hu hH

end Board
end Gauge
end Critical.Shield.Method.Vary
