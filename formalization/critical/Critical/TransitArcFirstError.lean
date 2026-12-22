import Critical.TransitArcFirstPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcErrorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem first_error_cost {ε H : ℝ} (hn : 1 ≤ N) (hl : N ≤ M) (hc : 1 ≤ C)
    (ht : (4800*C+3*C^2)/Real.sqrt N ≤ ε) (he : ε ≤ 1) (hH : 1280001 ≤ H) :
    (M^4)⁻¹ ≤ ε ∧ N*(6*(800/Real.sqrt N)*(C/N)+3*(C/N)^2) ≤ ε ∧
      2*N*(800/Real.sqrt N)^2 + ε ≤ H := by
  have hp := zero_lt_one.trans_le hn
  have hm := hp.trans_le hl
  have hs : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hn]⟩
  have h₀ := Real.sqrt_pos.mpr hp
  refine ⟨?_,?_,?_⟩
  · have hh : M ≤ M^4 := le_self_pow₀ (hn.trans hl) (by norm_num)
    rw [← one_div]
    refine le_trans ?_ ht
    exact (one_div_le_one_div_of_le h₀ (hs.trans (hl.trans hh))).trans
      (div_le_div_of_nonneg_right (by linarith only [hc,sq_nonneg C]) h₀.le)
  · calc
      _ = 4800*C/Real.sqrt N+3*C^2/N := by field_simp; ring
      _ ≤ 4800*C/Real.sqrt N+3*C^2/Real.sqrt N := add_le_add_left
        (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*C^2) h₀ hs) _
      _ ≤ _ := by rwa [← add_div]
  rw [div_pow,Real.sq_sqrt hp.le,← mul_div_assoc,mul_right_comm, mul_div_cancel_right₀ _ hp.ne']
  linarith only [he,hH]

def firstSpread {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (F : Y → ℝ) (C N : ℝ) :=
  ∃ c : ℝ, Integrable (fun z => (F z-c)^2) μ ∧ (∫ z, (F z-c)^2 ∂μ) ≤ (C/N)^2/4

theorem firstSpread.paid {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {F : Y → ℝ}
    (h : firstSpread μ F C N) (hc : 1 ≤ C) (hn : 0 < N) (ha : A ≤ (1/N)^2/4) :
    ScatterCost μ F A (C/N) := by
  obtain ⟨c,hi,hh⟩ := h
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1/N)
    (div_le_div_of_nonneg_right hc hn.le) 2
  exact ⟨c,hi,by linarith only [he,ha,hh]⟩

end Gauge
end Critical.Shield.Method.Vary
