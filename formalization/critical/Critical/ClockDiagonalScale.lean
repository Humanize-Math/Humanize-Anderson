import Critical.ClockDiagonalBudget

/-! Scale separation absorbs the truncation and the inverse-variance losses. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



theorem scale_budget (hr : r.c ≤ 1/2) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A →
      let ε := Real.exp (-(2*r.c*N))+4*Real.exp (-A)
      4*ε ≤ fieldCost r.K N r.c ∧
        (36*(4*ε)*(16*N)+2*(3*ε)*(16*N)^2)/d₀ ≤ fieldCost r.K N r.c := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Reset.eventually_poly r.rate 2 (19200/d₀)] with N hN hn
  intro A ha ε
  let E := Real.exp (-(2*r.c*N))
  let D := Real.exp (-r.c*N)
  have he : 0 < E := Real.exp_pos _
  have hd : 0 < D := Real.exp_pos _
  have hc : ε ≤ 5*E := by
    have hh : Real.exp (-A) ≤ E := Real.exp_le_exp.mpr (by
      linarith only [ha,mul_le_mul_of_nonneg_right hr (zero_le_one.trans hN)])
    unfold ε
    change E+4*Real.exp (-A) ≤ _
    linarith only [hh]
  have h₀ : E ≤ D :=
    Real.exp_le_exp.mpr (by linarith only [mul_nonneg r.rate.le (zero_le_one.trans hN)])
  have h₁ : D ≤ fieldCost r.K N r.c := le_mul_of_one_le_left hd.le (by linarith only [r.size])
  constructor
  · exact (show 4*ε ≤ 20*D by linarith only [hc,h₀]).trans
      (mul_le_mul_of_nonneg_right (by linarith only [r.size] : 20 ≤ r.K) hd.le)
  refine le_trans ?_ h₁
  rw [div_le_iff₀ d₀_range.1]
  have h₂ : (19200/d₀)*N^2*E ≤ D := by
    refine (mul_le_mul_of_nonneg_right hn he.le).trans_eq ?_
    unfold E D
    rw [← Real.exp_add]
    congr 1
    ring
  have h₃ : N ≤ N^2 := by nlinarith only [hN]
  have h₄ : 19200*N^2*E ≤ D*d₀ := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ d₀_range.1] at h₂
    exact h₂
  linarith only [h₄,mul_le_mul_of_nonneg_right hc (zero_le_one.trans hN),
    mul_le_mul_of_nonneg_right hc (sq_nonneg N),mul_le_mul_of_nonneg_right h₃ he.le]

end Gauge
end Critical.Shield.Method.Vary
