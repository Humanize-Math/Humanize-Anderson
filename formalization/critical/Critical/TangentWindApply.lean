import Critical.TangentWindEstimate
import Critical.TangentFourthExpense

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthApplyTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (even Estimate)

open TwoLoop.Return.Difference.Fourth (tariff iter diff)
open TwoLoop.Return.Difference.Fourth.Wind (windPrice eight_le)
variable {Q : KineticMatrix}

theorem shift_iteration {U : Op} {l : I} {f : I → ℝ}
    (h : Translated U l f) (ds : List I) :
    ∃ k : I, Translated (Outer.Block.bracketList ds U) k (iter ds f) := by
  induction ds generalizing l U f with
  | nil => exact ⟨l,h⟩
  | cons d ds ih =>
    have he : Translated (bracket (Outer.Modulation.shift d) U) (d+l)
        (TwoLoop.Return.Difference.Fourth.diff d f) := by
      simpa only [TwoLoop.Return.Difference.Fourth.diff,add_comm d _] using h.next d
    exact ih he

theorem jet_brackets (v : State) (hQ : matrixCube Q (1/8)) (ht : 0 < t)
    (hs : 0 < σ) (he : t=σ^2) :
    Outer.Block.Oscillates σ (windPrice*‖Trajectory.Body.kinetic v‖) (jetFree v Q hQ t ht) := by
  subst t
  have hw : 0 ≤ windPrice := le_trans (by norm_num) eight_le
  refine ⟨by positivity,?_⟩
  intro ds hd
  obtain ⟨k,hk⟩ := shift_iteration (jetFree_translated v hQ ht) ds
  have hh := Fourth.tariff_nonneg ds
  exact hk.norm (by positivity) (Fourth.Wind.symbol_iter hs hQ (norm_nonneg _) (cube v le_rfl) ds hd)

theorem quad_brackets {Z : Type} [MeasurableSpace Z] {μ : ProbabilityMeasure Z}
    {δ X Y : ℝ} (a : Contact Z δ) (v : State) (hQ : matrixCube Q (1/8))
    (ha : a.a = matrixHeat Q hQ) (hs : 0 < σ) (ht : a.S=σ^2)
    (hx : Outer.Block.Rows μ Set.univ 2 4 σ X a.field)
    (hy : Outer.Block.Rows μ Set.univ 2 4 σ Y (liftOp a)) :
    Outer.Block.Fourth μ Set.univ σ (16*(2^4*(windPrice*‖Trajectory.Body.kinetic v‖)*X)*Y)
      (fun z k => (matrixQuad a v k z).re) := by
  let T : Z → Op := fun _ => jetFree v Q hQ a.S a.positive
  have he := jet_brackets v hQ a.positive hs ht
  have hh : Outer.Block.Steady μ Set.univ 4 σ (windPrice*‖Trajectory.Body.kinetic v‖) T :=
    Outer.Block.Steady.of_ae (.of_forall fun _ => he) he.positive
  refine ((hh.mul (by decide) hs.le hx).fourth hs.le hy).transfer (.of_forall fun z => ?_)
  funext k
  rw [matrixQuad,correction_eq,kinetic_action a v hQ ha]
  rfl
end Shot
end Gauge
end Critical.Shield.Method.Vary
