import Critical.AnnulusStrongGrid
import Critical.AnnulusCellMoments
import Critical.TransitEndMoment

/-! Clipped input readings imply the moment condition of the last block. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFiniteGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

namespace Room

variable (h : s.Room w)
local instance annularFiniteGridSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularFiniteGridBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise




variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
  {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))}


namespace GridMotion
variable {h : s.Room w} (d : h.GridMotion j Γ I)

theorem moment (ha : 1 ≤ A) (hb : ∀ i t x, |d.measures.G i t x| ≤ M) (hm : 0 ≤ M)
    {k : ℕ} (hk : k ≠ 0) {l : ℕ} (hl : l ≤ s.grid.k) :
    MemLp (d.response l) k ((ν₀).restrict (h.safe l)) := by
  have he : MemLp (d.perturb.average (d.offset : Measure Γ)) k ν₀ :=
    (d.pairs.stencil j).average_moment d.measures hb hm hk
  apply (he.restrict (h.safe l)).of_le_mul
    (c:=(motionBudget s:ℝ) * ‖h.combined (coord (j+1)) l‖) (d.strong ha hl)
  filter_upwards with z
  exact ((h.jointRate (coord (j+1)) l z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.jointRate_bound (coord (j+1)) hl z) (norm_nonneg _))

def endBlock (p : s.Shot y) (h : s.Room w) (a : ℝ)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ha : 1 ≤ A)
    (D : Tangent.Match.Velocity Lifts.MatrixData → h.GridMotion (s.grid.firstFace y) Γ I)
    (hb : ∀ X, ∃ M : ℝ, 0 ≤ M ∧ ∀ i t x, |(D X).measures.G i t x| ≤ M) :
    Gauge.EndBlock p h a :=
  Gauge.EndBlock.ofMotion p h hw a (fun X => (D X).response (s.grid.firstFace y)) (by
    intro X
    obtain ⟨C,hC,hb'⟩ := hb X
    simpa using (D X).moment ha hb' hC (by decide : (128:ℕ) ≠ 0) p.bound)

end GridMotion
end Room
end Gauge
end Critical.Shield.Method.Vary

