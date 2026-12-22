import PaperAlignment.CommonPhiMicroMesh

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiWalkWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {X L : ℝ}

theorem scale_window (q : Plan β) {K : ℝ} (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 1 ≤ B → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {a : Gauge W φ m B n} {i : Cutoff} {j : ℕ},
      (n:ℝ) ≤ i.length → j < a.grid.k →
        a.grid.t (j+1) ≤ Real.exp (c*Real.sqrt n)*i.ε^2 →
        (2*(j:ℝ)+1+1)^2 ≤ K*n := by
  let y := Real.log (1+q.setup.g)
  have hg := q.setup.ratio
  have hy : 0 < y := Real.log_pos (lt_add_of_pos_right _ hg)
  let c := y*Real.sqrt K/4
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro B hB
  have hB' := zero_lt_one.trans_le hB
  let d := Real.log (meshRatio B)+y
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((d/c)^2))] with n hn
  intro Ω _ P W φ m a i j hi hj ht
  have hs : (1+q.setup.g)^j ≤ Real.exp (c*Real.sqrt n)*meshRatio B := by
    apply le_of_mul_le_mul_right _ (a.grid.pos 0)
    rw [←mesh_product (a:=a) hj,mul_assoc]
    exact (a.grid.step j hj).1.trans (ht.trans
      (mul_le_mul_of_nonneg_left (mesh_start (a:=a) hi) (Real.exp_pos _).le))
  have hl := Real.log_le_log (by positivity) hs
  rw [Real.log_pow,Real.log_mul (Real.exp_pos _).ne'
    (show meshRatio B ≠ 0 by unfold meshRatio; positivity),Real.log_exp] at hl
  have hd : d ≤ Real.sqrt n*c := (div_le_iff₀ hc).mp (Real.le_sqrt_of_sq_le hn)
  have hh : 2*(j:ℝ)+1+1 ≤ Real.sqrt K*Real.sqrt n := by
    apply le_of_mul_le_mul_left _ hy
    change (j:ℝ)*y ≤ _ at hl
    unfold d c at hd
    unfold c at hl
    linarith only [hd,hl]
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hK.le,Real.sq_sqrt (Nat.cast_nonneg _)]

end PhiPlane
end Critical.Shield.Prescribed
