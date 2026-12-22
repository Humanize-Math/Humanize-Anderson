import Critical.AnnulusFreeCrudeJumps
import Critical.AnnulusFreeTrialSums

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialMomentJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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


open Channel Local Lattice FreeSum Even Metric Shot Room
open Tangent.Radii
open Lifts (MatrixData)
local notation "Atom" => UnitTorus × UnitTorus
local notation "Column" => Tangent.Match.Velocity MatrixData
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {i : ℕ} {θ H D₀ κ δ : ℝ} {E : Set (ℕ → Ω)}


namespace Board
open Alarm.OffBall Alarm.Selection

theorem SensorSetup.trial_jumps {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ δ : ℝ}, 0 < θ → 0 < δ → ∀ M : ℝ,
    ∀ᶠ N in atTop, ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M),
      w ∈ Plate β J A → 0 < w.2.1.2.1 → ‖w.2.1.2.1‖ ≤ 1 →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      d.SafeCost → (∀ i, ∀ h : i ≤ Tangent.Radii.count N A θ, d.Calibrated h) →
      ∀ X : Column, ∀ i, ∀ hi : i ≤ Tangent.Radii.count N A θ,
      d.CrudeJump K hi X δ ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ := by
  filter_upwards [Room.trial_sums g hB family hT hh hδ hβ hgauge] with R hj
  filter_upwards [hj] with J hj
  intro θ δ ht' hδ' M
  have hp := div_pos hδ' (show (0:ℝ) < 3 by norm_num)
  filter_upwards [eventually_ge_atTop (64:ℝ),retention W φ m B hh,
    charged_moment W φ m B hh,crude_budget M ht' hp,hj hδ'] with N hN hr hm hb hj
  intro A w s d hw hg hx hrun hs hc X i hi
  have hA := s.pos
  have hh₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [hA]).trans hw.1
  let v := forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hf : ‖v‖ ≤ Real.exp (13*A)*‖v‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
  refine hj d hw hg hrun hi X (d.crude_slices hb hi X hg (norm_nonneg v) ?_
    (d.crude_read hi (hr d hh₀ hx) hs (hm d hh₀ hx X hf) hf hN (norm_nonneg v)))
  intro j _ hj
  rw [(hc j hj).1]
  exact (hc j hj).2.1.trans (neg_le_abs _)

end Board
end Gauge
end Critical.Shield.Method.Vary
