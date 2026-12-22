import Critical.TransitArcCellTest

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellSlopesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


def MassMotion (M N J σ : ℝ) (b : ℝ → State) (r : ℝ) : Prop :=
  |σ⁻¹*deriv (fun u => (b u).1) r*(Real.exp (-M))^2| < J/Real.sqrt N

theorem Line.cell_step {v : Gauge W φ m B M}
    (hf : v.Line b r l) (hn : 0 < N) (hj : 800 < J)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hd : MassMotion M N J σ b r) :
    ∀ᶠ u in 𝓝[≠] r, FirstCellStep M N J (b u) (b r) (σ⁻¹*(u-r)⁻¹) := by
  have ha := ((hasDerivAt_iff_tendsto_slope.mp hf.smooth).const_mul σ⁻¹).abs
  have hb := (((hasDerivAt_iff_tendsto_slope.mp hf.mass.hasDerivAt).const_mul
    σ⁻¹).mul_const ((Real.exp (-M))^2)).abs
  have hp := hl.trans_lt (div_lt_div_of_pos_right hj (Real.sqrt_pos.mpr hn))
  filter_upwards [ha.eventually (ge_mem_nhds hp),hb.eventually (ge_mem_nhds hd)]
    with u h₁ h₂
  simp only [slope_def_field,div_eq_mul_inv] at h₁ h₂
  constructor
  · rw [mul_assoc,mul_comm (u-r)⁻¹]; exact h₁
  rw [mul_assoc σ⁻¹,mul_comm (u-r)⁻¹]; exact h₂

theorem first_kinetic_step (hσ : 0 < σ)
    (hL : HasDerivAt (fun u => kinetic (b u)) (σ • L) r) (hl : ‖L‖ ≤ 1) :
    ∀ᶠ u in 𝓝[≠] r, ∀ i j, |σ⁻¹*(u-r)⁻¹| * |G (b u) i j - G (b r) i j| ≤ 2 := by
  have he := ((hasDerivAt_iff_tendsto_slope.mp hL).const_smul σ⁻¹).norm
  rw [inv_smul_smul₀ hσ.ne'] at he
  filter_upwards [he.eventually (ge_mem_nhds
    (hl.trans_lt (by norm_num : (1:ℝ) < 2)))] with u h
  intro i j
  rw [slope_def_module,smul_smul,norm_smul,Real.norm_eq_abs] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) h
  simp only [G,Matrix.of_apply,add_sub_add_left_eq_sub]
  exact (Real.norm_eq_abs _).symm.trans_le
    (norm_le_pi_norm (kinetic (b u) - kinetic (b r)) (Trajectory.Body.index i j))

end Gauge
end Critical.Shield.Method.Vary
