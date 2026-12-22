import Critical.TransitArcOriginScale
import Critical.TransitArcOriginRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcJetSpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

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


open Tangent.Origin Tangent.Radii

theorem jet_speed (p₁ : Fit N M θ) (hm : cellMassSpeed M N J σ b r)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hJ : J ≤ Real.exp M) (h₀ : 800 ≤ Real.exp M) :
    ‖((0:ℝ),arcDirection b r l (σ • L),(0:State))‖ ≤ Real.exp (7*M)*σ := by
  let v := deriv (fun u => (b u).1) r
  let t := Tangent.Radii.radius N M θ 0
  have hn := p₁.positive.le
  have hp := zero_lt_one.trans_le hn
  have hx : 0 < M := hp.trans_le p₁.low
  have he := origin_mass p₁ hm hs
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at he
  have h₁ : Real.exp (-(6*M)) ≤ t^2 := by
    refine le_trans (b:=Real.exp (-3*N)^2) ?_ (pow_le_pow_left₀ (Real.exp_pos _).le p₁.origin.1 2)
    rw [sq,←Real.exp_add,Real.exp_le_exp]
    linarith only [p₁.low]
  have h₂ : |v| ≤ Real.exp (7*M)*σ := by
    have hh := (mul_le_mul_of_nonneg_right h₁ (abs_nonneg v)).trans
      (he.trans (mul_le_mul_of_nonneg_right hJ hs.le))
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),←mul_assoc,←Real.exp_add] at hh
    rwa [show 7*M = 6*M+M by ring]
  have h₃ : 800 ≤ Real.exp (7*M) := h₀.trans (Real.exp_le_exp.mpr (by linarith only [hx]))
  have h₄ : |l| ≤ Real.exp (7*M)*σ := (origin_slope hl hs).trans
    ((div_le_self (by positivity) (Real.one_le_sqrt.mpr hn)).trans
      (mul_le_mul_of_nonneg_right h₃ hs.le))
  have h₅ : ‖σ • L‖ ≤ Real.exp (7*M)*σ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le hL).trans
      (le_mul_of_one_le_left hs.le (by linarith only [h₃]))
  simp only [arcDirection,Prod.norm_def,Real.norm_eq_abs,norm_zero,abs_zero,max_le_iff]
  exact ⟨by positivity,⟨⟨h₂,h₄,h₅⟩,by positivity⟩⟩

end Gauge
end Critical.Shield.Method.Vary
