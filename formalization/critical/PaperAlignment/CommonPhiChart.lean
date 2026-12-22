import PaperAlignment.CommonPhiTape
import PaperAlignment.CommonPhiSpins
import Critical.AnnulusRawGrid

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiChartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
namespace PhiPlane
open Gauge (amplification amplification_nonneg gateRate gateRate_nonneg historyExponent jitterRate
  jitter_nonneg jitter_control)
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z z' : ℕ → Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

open Tangent.Cylindrical
open Gauge.Room (motionBudget motionBudget_eq)
local instance commonPhiChartRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiChartRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Channel
open scoped ScoreNoise
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] Gauge.Room.dual

def sheet (hj : j ≤ a.grid.k) :
    Inputs P₀ (h.tape j) (h.phase j ∘ restore W) (Channel.inject (h.channels j))
      (h.potential_factor hj).choose (motionBudget a) where
  measured := h.measured_tape j
  lip := (h.potential_factor hj).choose_spec.1
  value := (h.potential_factor hj).choose_spec.2
  grad := ((h.shifts_tape j).variation (h.potential_factor hj).choose_spec.1).some

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ν : Measure Γ} [IsProbabilityMeasure ν]
  (d : Channel.Stencil Γ I (j+1) n) (r : Raw.Readings (h.channels j) Γ I n)
  {δ : ℝ} (p : Exposure (ℕ → Ω) hₐ s δ) (hj : j ≤ a.grid.k)

theorem spin_charts (hn : 1 ≤ n) (he : p.bare.V = h.phase j ∘ restore W)
    (hr : StronglyMeasurable p.resolved) :
    Nonempty (p.Transport P₀ (r.motion W d) ν (Region.compressed p.resolved (h.sheet hj).rate)
      ((time s / δ)^2 * ((motionBudget a:ℝ) * ‖Channel.inject (h.channels j)‖))) ∧
    ν.real univ * (∫ u, ‖(r.motion W d).raw u.2 u.1‖^2 ∂(P₀).prod ν) ≤ Real.exp (52*n) := by
  obtain ⟨c,hc,ht⟩ := r.pack W d (ρ:=ν) hn
  let g : Inputs P₀ (h.tape j) p.bare.V (Channel.inject (h.channels j))
      (h.potential_factor hj).choose (motionBudget a) :=
    { h.sheet hj with value := by rw [he]; exact (h.sheet hj).value }
  exact ⟨⟨p.spinTransport g c ht hr⟩,hc⟩

#print axioms spin_charts
end PhiPlane
end Critical.Shield.Prescribed
