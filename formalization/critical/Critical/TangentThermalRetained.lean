import Critical.TangentThermalFull
import Critical.TangentFlowSpaceTravelled

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalRetainedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
/-- The compensated physical quadratic derivative on the common safe
samples. No Gaussian velocity survives as a separate slot. -/
def testedMark (X : TangentV) {j : ℕ} (hj : j ≤ endIndex)
    {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends) :=
  let v := forward (r₀) w.2.1.2.1 X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  Shot.keptMark ((h₀).contact hl ht) ((h₀).safe l) (fun z => (h₀).tangentJet l z v)
    ((d.motion hj X).response l) v.2.1 a p

def KeptMoments (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      ∀ p : Ends, KeptWindow W (d.testedMark X (lagged hj) h₁ hx p) p N θ c d' (radiusTime b)
        (Cubic.Warm.reach N*H/(radiusTime b)^3) (insertionRate N*g^2*H/(radiusTime b)^3)

variable {d} {c F : ℝ}

theorem KeptMoments.single {hj : j < endIndex}
    (h : d.KeptMoments X hj w.2.1.2.1 H c F)
    (hs : d.SafeCost) (hp : w ∈ Plate β J A) (hr : ReadySwitch s)
    (hw : d.Travelled) (hsc : d.Scalable X H (2*historyExponent m+60))
    (hb : 128*64*exists_physicalHeatVector_norm_le_inverse.choose/β ≤ Real.exp A)
    (hc : 32*(historyExponent m+512) ≤ crudePrice m + 2)
    (hH : 0 ≤ H) : d.SingleMoments X hj w.2.1.2.1 H c F := by
  intro l hl t hx h₂ h₁ U a Z p
  let v := forward (r₀) w.2.1.2.1 X
  have he : (ν₀).real ((h₀).safe l)ᶜ ≤ Real.exp (-(32*(historyExponent m+512))*A) := by
    refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr
      (Shot.later_safe (h₀) hl.2))) ?_
    exact (hs _ hj).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc) s.pos.le))
  obtain ⟨_,_,hg,_⟩ := Room.unmarked_strength hp (d.fit.positive.le.trans d.fit.low)
  have he' := hsc.rejected (lagged hj) h₁ hx hr hb hH p he
  have hu : radiusTime t ≤ 1 := by
    have hu := (h₀).observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  refine (h l hl t hx h₂ p).restore ?_ he' d.fit.positive.le d.fit.low hg
    (Alarm.Mass.pos t) hu hH
  obtain ⟨q,hq,_⟩ := hw (lagged hj) X h₁ hx
  have hf := (h₀).form_calibrated U a d.room h₁ hx v (Cubic.Warm.sample p)
  exact (hf.correct hq).1.finite.aestronglyMeasurable

end Board
end Gauge
end Critical.Shield.Method.Vary
