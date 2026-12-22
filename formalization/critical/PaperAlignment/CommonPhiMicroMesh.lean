import PaperAlignment.CommonPhiMicroBound

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroMeshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Gauge.Shot (channel)
variable {κ C η : ℝ}


open Micro
local notation "c₀" => cutoffGreenSymbol (a.grid.t (j+1)) 1

def meshRatio (B : ℝ) : ℝ := Real.exp 2 * (8*(2+1+B+1))

include hj in
theorem mesh_product : a.grid.t j = (1+q.setup.g)^j * a.grid.t 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←a.grid.full j hj,ih (Nat.lt_of_succ_lt hj),pow_succ',mul_assoc]

theorem mesh_start {i : Cutoff} (hi : n ≤ i.length) :
    i.ε^2 ≤ meshRatio B * a.grid.t 0 := by
  have hb := (a.start 0).hb
  have hp := a.pos
  have hd : 0 < 8*(2+1+B+1) := by positivity
  have he : i.ε^2 = Real.exp (-(2*i.length)) := by
    rw [Real.exp_neg,←Seed.inv_sq,one_div,inv_inv]
  rw [meshRatio,a.grid.start,Seed.micro,record_length,he,mul_assoc,
    mul_div_cancel₀ _ hd.ne',←Real.exp_add,Real.exp_le_exp]
  linarith only [hi,Nat.floor_le hp.le]

theorem mesh_growth (q : Plan β) :
    ∃ d : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {B n R : ℝ} {a : Gauge W φ m B n} {i : Cutoff} {j : ℕ},
      n ≤ i.length → 0 < R → j < a.grid.k → a.grid.t (j+1) ≤ R*i.ε^2 →
      microGrowth q ^ j ≤ (R*meshRatio B)^d := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (microGrowth q) (lt_add_of_pos_right 1 q.setup.ratio)
  refine ⟨d,?_⟩
  intro Ω _ P W φ m B n R a i j hi hR hj ht
  have hg := q.setup.ratio
  have hp := zero_le_one.trans (growth_one q)
  have he : (1+q.setup.g)^j ≤ R*meshRatio B := by
    apply le_of_mul_le_mul_right _ (a.grid.pos 0)
    rw [←mesh_product (a:=a) hj,mul_assoc]
    exact (a.grid.step j hj).1.trans (ht.trans
      (mul_le_mul_of_nonneg_left (mesh_start (a:=a) hi) hR.le))
  refine (pow_le_pow_left₀ hp hd.le j).trans ?_
  rw [←pow_mul,mul_comm d j,pow_mul]
  exact pow_le_pow_left₀ (by positivity) he d

end PhiPlane
end Critical.Shield.Prescribed
