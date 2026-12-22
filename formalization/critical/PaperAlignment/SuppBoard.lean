import PaperAlignment.CrudeLocality
import PaperAlignment.CrudeExponent
import Critical.SpatialRestartSignal
import Critical.SpatialRestartExclusion
import FixedMass.Talenti

/-! Charges for the physical good set and for arbitrary earlier
boundaries. The same choice works for all measurement centres. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance suppBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ

def pastExponent (m : Method q.setup) (K : ℝ) := frozenExponent q m.H K + 1 + 4

theorem pastExponent_pos (m : Method q.setup) (K : ℝ) : 0 < pastExponent m K := by
  unfold pastExponent
  rw [frozenExponent_eq]
  linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le, historyExponent_nonneg m]

theorem past_safe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hcover : RestartCover W φ m B K)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, ∀ {A θ M : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) R →
        ∀ {t : ℝ} (_ : s.Shot t), t ≤ -A/100 →
          (ν₀).real (d.room.self_of_nhds.safe (s.grid.firstFace t))ᶜ ≤
            Real.exp (-(2*(pastExponent m K+1)+2)*A)^128 := by
  have he := arbitrary_safe (restartPrice_nonneg m K) family hh hB hδ hβ
    FixedMass.talenti_sharp_sobolev_four hg hcover.1 hcover.2
  filter_upwards [he] with R he
  filter_upwards [he] with J he
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop T] with N hn
  intro A θ M s w d hw ht t a h
  refine (hT A (hn.trans d.fit.low) d.room hw ht a h).trans ?_
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  have hc := pastExponent_pos m K
  unfold restartPrice pastExponent
  unfold pastExponent at hc
  linarith only [mul_pos hc s.pos,s.pos]

theorem past_bound (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∀ᶠ N in atTop, ∀ {A θ M J : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 → ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        scaling w A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H →
      ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j ≤ s.grid.k)
        {t : ℝ} (ht : t ∈ s.grid.arc j) (x : PT),
        Bound ((ν₀).restrict (d.room.self_of_nhds.safe j)) (2*128) (d.rowEntry hk X hj ht x)
          (Real.exp (pastExponent m K*A)*H) := by
  filter_upwards [high_uniform W φ m B zero_lt_one hl (by decide : 0 < 128),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Room.crudeReserve q B)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3*crudeRowRate β))] with N h hr hl
  intro A θ M J s w d hw hv X H hf hs k hk j hj t ht x
  have ha : A/2 ≤ -w.1 := by linarith only [hw.1,s.pos]
  have hi := h d ha hv X hf hs
  have hu := Real.exp_le_exp.mpr d.fit.low
  have he := (d.all_radii hi (by decide) (hr.trans hu) (hl.trans hu) hk hj ht).2 x
  exact (he.mono_measure Measure.restrict_le_self).bound (d.rowEntry_measured hk X hj ht x)

end Board
end Gauge
end Critical.Shield.Method.Vary
