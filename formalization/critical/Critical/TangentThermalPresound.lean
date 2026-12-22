import Critical.TangentThermalPrebatch
import Critical.TransitCloudJoint
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalPresoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


open Alarm.OffBall

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem clip_room (hH : crudePrice m + 2 ≤ H) (h : Clipping W φ (2*H) B) :
    Clipping W φ (cloudRate m+10) B := by
  obtain ⟨T,ht⟩ := h
  have he : cloudRate m+10 ≤ 2*H := by
    unfold cloudRate
    linarith only [hH,crudePrice_history m,historyExponent_nonneg m]
  exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add he (le_refl 1))) i.length_pos.le))⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sound_room (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hH : crudePrice m + 2 ≤ H) (hc : Clipping W φ (2*H) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ r : ℕ, ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) → d.Sound n r := by
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have he : 0 ≤ cloudRate m := by
    unfold cloudRate
    linarith only [historyExponent_nonneg m]
  have hw := late_survey_quarter W φ m hB family he (clip_room hH hc) hT hh
    (by linarith only [hδ,q.beta]) hβ hg
  filter_upwards [ht.eventually hw] with R h₅
  filter_upwards [h₅] with J h₈
  obtain ⟨n,hn,h₁⟩ := h₈
  refine ⟨n,hn,?_⟩
  intro r
  filter_upwards [h₁ (historyWidth (2*n*r))] with A ha N θ M s w d hp hs
  let h := d.room.self_of_nhds
  let p := s.scheduled d.fit d.small (le_refl _)
  have hy : Real.log (Tangent.Radii.radius N A θ (Tangent.Radii.count N A θ)) = -A/100 := by
    rw [Tangent.Radii.radius,if_neg (lt_irrefl _),Real.log_exp]
  have hu : s.BeforeShot w (Real.log (Tangent.Radii.radius N A θ (Tangent.Radii.count N A θ))) (2*R) := by
    rw [hy]
    exact fun i hi t h ht => (s.ratio_le w i t _).mpr (hs i hi t h ht.le)
  exact ⟨h.measurable_scatter _ _ _,ha s p h hp hy.ge hu d.room⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
