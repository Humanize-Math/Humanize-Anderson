import Critical.AnnulusFreeRareRecall
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped ENNReal FixedMass NNReal InnerProductSpace
local instance jointSweepRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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
theorem sweep_rate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ J M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → ∀ i l, l ≤ s.grid.k → ∀ z,
        ‖d.room.self_of_nhds.jointRate (coord i) l z‖ ≤ Real.exp ((historyExponent m+16)*A) := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (Room.coord_small (W:=W) (B:=B) φ m)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (4*φ.radius)] with
    N hN hφ A θ J M w s d hp i l hl z
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let g := d.room.self_of_nhds
    have hu : g.data.i.ε = Real.exp (-(-w.1)) := record_scale g.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hp.1,s.pos,Real.add_one_le_exp (-w.1)]
  refine ((d.room.self_of_nhds.jointRate_bound (coord i) hl z).trans
    (h₀ A (hN.trans d.fit.low) _ heps i l hl)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (by nlinarith only [q.beta,q.short,mul_le_mul_of_nonneg_left q.short q.beta.le])

end Board
end Gauge
end Critical.Shield.Method.Vary
