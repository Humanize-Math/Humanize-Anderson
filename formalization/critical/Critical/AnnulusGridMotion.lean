import Critical.AnnulusGrid
import Critical.AnnulusBlockRow

/-! T:Z and admissibility for motions of the true recorded noise.
A grid, local scalar tests and the law of grid offsets determine every direction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularActualGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annularActualGridSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularActualGridBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local

structure GridMotion (h : s.Room w) (j : ℕ) (Γ I : Type) [MeasurableSpace Γ] where
  offset : ProbabilityMeasure Γ
  pairs : GridPairs Γ I A
  measures : Stencil.Observations W (h.channels j) Γ I A

namespace GridMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (d : h.GridMotion j Γ I)

def perturb : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1)) :=
  ((d.pairs.stencil j).condition d.measures).motion

def response : ℕ → (ℕ → Ω) → Operator :=
  h.jointResponse (coord (j+1)) d.perturb (d.offset : Measure Γ)

def offsets (ha : 1 ≤ A) : Offsets W (h.channels j) d.perturb (d.offset : Measure Γ) A :=
  (d.pairs.stencil j).hasOffsets d.measures ha (by
    rw [measureReal_def,measure_univ,ENNReal.toReal_one]
    exact Real.one_le_exp (by linarith only [ha]))

theorem later (v : Input) (hw : ∀ᶠ u in 𝓝 w, s.Room u) {i : ℕ}
    (hj : j ≤ s.grid.k) (ha : 1 ≤ A) (hl : ∀ p ∈ d.pairs.active, d.pairs.level p.1 ≤ i) :
    Gauge.Shot.Propagates h v d.response i j := by
  refine h.inactive_offsets (d.offsets ha) v hw hj ?_
  intro l ht
  exact .of_forall (d.pairs.after j (l+1) (fun p hp =>
    Nat.lt_succ_of_le ((hl p hp).trans (Finset.mem_Ico.mp ht).1)))

theorem measured (p : s.Shot y) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    {X : Tangent.Match.Velocity Lifts.MatrixData} (hx : X.1 = 1)
    (a : ℝ) {l : ℕ} (hl : l ≤ s.grid.k) (ha : 1 ≤ A) :
    AEStronglyMeasurable (p.blockRow h a X (d.response l))
      (Measure.restrict ν₀ (h.safe (s.grid.firstFace y))) :=
  p.blockRow_response h hw hx hl (d.offsets ha)

theorem transport (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (h : s.Room w) (p : s.Shot y), h.data.i.ε * φ.radius < 1 / 2 →
      ∀ {Γ I : Type} [MeasurableSpace Γ] (d : h.GridMotion (s.grid.firstFace y) Γ I),
        p.Transport h (d.response (s.grid.firstFace y)) ∧
        p.FixedTransport h (d.response (s.grid.firstFace y)) ∧
        ∀ l ≤ s.grid.k, Integrable (fun z => ‖d.response l z‖^2) (Seed.product P : Measure (ℕ → Ω)) ∧
          (∫ z, ‖d.response l z‖^2 ∂(Seed.product P : Measure (ℕ → Ω))) ≤ Real.exp (crudePrice m*A) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),offsets_good W φ m B,offsets_cost W φ m B]
    with A ha hg hc
  intro s w y h p he Γ I _ d
  exact ⟨(hg h p he (d.offsets ha)).1,(hg h p he (d.offsets ha)).2,hc h he (d.offsets ha)⟩

end GridMotion
end Room
end Gauge
end Critical.Shield.Method.Vary

