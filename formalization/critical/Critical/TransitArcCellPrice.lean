import Critical.TransitArcCellNatural

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "Z₀" => Tape 0


def arcFee (N : ℝ) :=
  let C := N^(49/100:ℝ)
  4800*C/Real.sqrt N+3*C^2/N

theorem arcFee_bound (hn : 1 ≤ N) : arcFee N ≤ 4803/N^(1/100:ℝ) := by
  let C := N^(49/100:ℝ)
  have hp := zero_lt_one.trans_le hn
  have hc : 0 < C := by unfold C; positivity
  have hs : Real.sqrt N = C*N^(1/100:ℝ) := by
    unfold C
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp]
    norm_num
  have ht := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/100)
  change 4800*C/Real.sqrt N+3*C^2/N ≤ _
  conv_lhs =>
    rhs
    rhs
    rw [← Real.sq_sqrt hp.le]
  rw [hs,mul_pow,show 4800*C/(C*N^(1/100:ℝ)) = 4800/N^(1/100:ℝ) by
    rw [mul_comm (4800:ℝ),mul_div_mul_left _ _ hc.ne'],
    mul_comm (3:ℝ),mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
    (zero_lt_one.trans_le ht) (le_self_pow₀ ht (by norm_num : (2:ℕ) ≠ 0)))).trans_eq ?_
  rw [← add_div]
  norm_num

theorem arcFee_margin (hn : 1 ≤ N) (hl : N ≤ M) :
    2048*(M^4)⁻¹ ≤ arcFee N := by
  have hp := zero_lt_one.trans_le hn
  have hs : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hn]⟩
  have hh : M ≤ M^4 := le_self_pow₀ (hn.trans hl) (by norm_num)
  have hc := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 49/100)
  simp only [arcFee,← div_eq_mul_inv]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2048)
    (Real.sqrt_pos.mpr hp) (hs.trans (hl.trans hh))).trans
    (div_le_div_of_nonneg_right (by linarith only [hc]) (Real.sqrt_nonneg _))

theorem arcFee_prices (hn : 1 ≤ N) (hl : N ≤ M) (ht : arcFee N ≤ ε)
    (he : ε ≤ 1) (hH : 1280001 ≤ H) :
    let C := N^(49/100:ℝ)
    (M^4)⁻¹ ≤ ε ∧ N*(6*(800/Real.sqrt N)*(C/N)+3*(C/N)^2) ≤ ε ∧
      2*N*(800/Real.sqrt N)^2 + ε ≤ H := by
  intro C
  have hp := zero_lt_one.trans_le hn
  have hs := Real.sqrt_pos.mpr hp
  refine ⟨(le_mul_of_one_le_left (by positivity : 0 ≤ (M^4)⁻¹) (by norm_num : (1:ℝ) ≤ 2048)).trans
    ((arcFee_margin hn hl).trans ht),?_,?_⟩
  · change 4800*C/Real.sqrt N+3*C^2/N ≤ ε at ht
    refine le_trans (le_of_eq ?_) ht
    field_simp
    ring
  rw [div_pow,Real.sq_sqrt hp.le,← mul_div_assoc,mul_right_comm, mul_div_cancel_right₀ _ hp.ne']
  linarith only [he,hH]

end Gauge
end Critical.Shield.Method.Vary
