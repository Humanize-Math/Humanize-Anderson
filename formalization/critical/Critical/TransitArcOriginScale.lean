import Critical.TransitArcMeanPhysicalBalance
import Critical.OriginSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem origin_mass (p₁ : Fit N M θ) (hm : cellMassSpeed M N J σ b r)
    (hs : 0 < σ) :
    |Tangent.Radii.radius N M θ 0 ^ 2 * deriv (fun u => (b u).1) r| ≤ J*σ := by
  let v := deriv (fun u => (b u).1) r
  let t := Tangent.Radii.radius N M θ 0
  have hn := zero_lt_one.trans p₁.positive
  have he := p₁.first.2
  have h₀ : t^2 ≤ Real.exp (-M)^2*N^(1/50:ℝ) := by
    have hp := pow_le_pow_left₀ (p₁.pos (Nat.zero_le _)).le he 2
    rw [mul_pow,← Real.rpow_mul_natCast hn.le] at hp
    norm_num at hp
    exact hp
  have h₁ : σ⁻¹ * |v| * Real.exp (-M)^2 * N^(1/50:ℝ) ≤ J := by
    unfold cellMassSpeed at hm
    rw [abs_mul,abs_mul,abs_inv,abs_of_pos hs,abs_of_nonneg (sq_nonneg (Real.exp (-M)))] at hm
    exact ((lt_div_iff₀ (by positivity : 0 < N^(1/50:ℝ))).mp hm).le
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_right h₀ (abs_nonneg v)).trans ?_
  exact le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul_of_nonneg_right h₁ hs.le)

theorem origin_slope (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hs : 0 < σ) :
    |l| ≤ 800*σ/Real.sqrt N := by
  rw [abs_mul,abs_inv,abs_of_pos hs,inv_mul_le_iff₀ hs] at hl
  exact hl.trans_eq (by ring)

theorem origin_price (hn : 1 ≤ N) (hs : 0 ≤ σ) (hd : δ < 1/200)
    (hj : 64*(J+40) ≤ Tangent.Origin.root N) :
    (J+40)*σ/Tangent.Origin.root N^4 ≤ N^(-(2*δ))*σ/64 := by
  have hp := zero_lt_one.trans_le hn
  have hx : 1 ≤ Tangent.Origin.root N := Real.one_le_rpow hn (by norm_num)
  have he : (Tangent.Origin.root N^2)⁻¹ ≤ N^(-(2*δ)) := by
    rw [Tangent.Origin.square hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hs)
    (by norm_num : (0:ℝ) ≤ 64))
  have hr := zero_lt_one.trans_le hx
  have h₀ := mul_le_mul_of_nonneg_right (hj.trans (le_self_pow₀ hx (by decide : (2:ℕ) ≠ 0))) hs
  rw [div_le_iff₀ (pow_pos hr 4)]
  have hid : (Tangent.Origin.root N^2)⁻¹ * σ/64 * Tangent.Origin.root N^4 = Tangent.Origin.root N^2 * σ/64 := by
    calc
      _ = ((Tangent.Origin.root N^2)⁻¹ * Tangent.Origin.root N^2)*(Tangent.Origin.root N^2 * σ/64) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_pos hr 2).ne',one_mul]
  rw [hid]
  linarith only [h₀]

end Gauge
end Critical.Shield.Method.Vary
