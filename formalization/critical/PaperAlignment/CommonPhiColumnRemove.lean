import PaperAlignment.CommonPhiColumnShift
import PaperAlignment.CommonPhiColumnChart

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiColumnRemoveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

variable [Nonempty Ω]

def testLift (j : ℕ) (i : Fin (a.grid.tiles j).n) (f : RareWeakPDETest) :=
  (h.testWindow j i (Classical.arbitrary (Space Ω))).view.adjoint f.asLp

def removeError (q : Plan β) (α : ℝ) (f : RareWeakPDETest) (u : ℕ) :=
  arrivalPrice α (10*q.setup.δ) * ‖f.asLp‖ * (TestingScale.energy f/(1+q.setup.g)^u)

theorem removeError_zero (q : Plan β) (α : ℝ) (f : RareWeakPDETest) :
    Tendsto (removeError q α f) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < 1+q.setup.g from lt_add_of_pos_right _ q.setup.ratio)).inv_tendsto_atTop
  simpa only [removeError,div_eq_mul_inv,mul_zero] using
    (hh.const_mul (TestingScale.energy f)).const_mul
      (arrivalPrice α (10*q.setup.δ)*‖f.asLp‖)

theorem remove_column (ha : 0 < α) (l : Direct.List) (r u : ℕ) (hu : u+1 ≤ j)
    (i : Fin (a.grid.tiles j).n)
    (hv : ∃ V : UnitTorusDomain, (V:UnitTorusL2) = h.testLift j i (l.probe r) ∧
      (τ) * ‖bareDomainOperator 1 V‖ ≤ TestingScale.energy (l.probe r)) (z : ℕ → Ω) :
    let b := j-(u+1)
    let hb := (Nat.sub_le j (u+1)).trans_lt hj
    let x := h.heatProbe ha l hj i r u (Classical.arbitrary (Space Ω))
    let t := a.grid.t (b+1)
    let Y := Alarm.diagonal (α₀) (h.stage b).ref t x
    let v := h.testLift j i (l.probe r)
    let R := h.inverseAt hb z
    |energyColumn t x Y R - rawDrift t v R| +
      |sizeColumn Y R - sizeColumn (t⁻¹ • v) R| ≤ removeError q α (l.probe r) u := by
  intro b hb x t Y v R
  let z₀ := Classical.arbitrary (Space Ω)
  obtain ⟨V,hV,hC⟩ := hv
  obtain ⟨hg,hc⟩ := h.allowed.phiSymbol hₐ b
  let p := h.medium (restore W z) b hb
  have hy : (x:UnitTorusL2) = terminalSmoothing α t ha.le p.step.pos V := by
    rw [hV]
    exact (h.heatProbe_spec hj ha l i r u z₀).1
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have hh := drift_column p hg (hc.trans (matrixKinetic_eq_heat hg)) hd ha
    (grid_subunit hb) V x hy
  have hr : p.step.R = R := h.medium_readout hb _
  rw [hr,hV] at hh
  refine hh.trans ?_
  have hn : ‖v‖ ≤ ‖(l.probe r).asLp‖ := (h.testWindow j i z₀).lift_norm _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hn (arrivalPrice_nonneg ha hd))
    (h.delayed_graph hj z₀ i u hu V hC) (mul_nonneg p.step.pos.le (norm_nonneg _))
    (mul_nonneg (arrivalPrice_nonneg ha hd) (norm_nonneg _))

end PhiPlane
end Critical.Shield.Prescribed
