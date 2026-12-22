import Critical.AnnulusFrozenInflation
import Critical.AnnulusFrozenClipped
import Critical.MeterSensorPhysical
import Critical.TransitFrozenCoupling
import Critical.SpatialFourthLink

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shortSensorLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}

open Shot
open scoped ContinuousMap

open VaryMatrix
namespace Room
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)

local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(n₀)*(r₁)

/-- The variational derivative only uses the action on the testing subspace. -/
theorem crude_slope_local (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D U : Op)
    (S : Set UnitTorus) (p : H)
    (he : ∀ f : UnitTorusDomain, Screen.Supported f S → D (f:H) = U (f:H)) :
    h.slope j z v D S p = h.slope j z v U S p := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hg := h.decision_gap hj z
  let f := (Local.maximizing S p ht hc hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.layer j z) τ S p f :=
    (Local.maximizing S p ht hc hg).choose_spec
  have eq : (fun n => -(Screen.form (kineticJet v.2.1) (f n) + Local.quad D (f n:H))) =
      fun n => -(Screen.form (kineticJet v.2.1) (f n) + Local.quad U (f n:H)) := by
    funext n
    unfold Local.quad
    rw [he _ (hf.1 n)]
  unfold slope Local.derivative
  simp only [dif_pos (And.intro ht (And.intro hc hg)),sensor_split]
  rw [eq]

theorem crude_mask_local (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D U : Op)
    (x : UnitTorus) (he : ∀ y, dist y x ≤ r₁ →
      ∀ f : UnitTorusDomain, Screen.Supported f (testing (range₀) y) → D (f:H) = U (f:H)) :
    h.maskRate j z v D x = h.maskRate j z v U x := by
  have hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hs : m.d.spread hr (h.frozenOutputRate j z v D) x =
      m.d.spread hr (h.frozenOutputRate j z v U) x := by
    change ContinuousMap.evalCLM ℝ x (m.d.spread hr (h.frozenOutputRate j z v D)) =
      ContinuousMap.evalCLM ℝ x (m.d.spread hr (h.frozenOutputRate j z v U))
    rw [Density.spread,Density.spread,
      ← (ContinuousMap.evalCLM ℝ x).integral_comp_comm (h.frozen_integrable hj z v D),
      ← (ContinuousMap.evalCLM ℝ x).integral_comp_comm (h.frozen_integrable hj z v U)]
    apply integral_congr_ae
    filter_upwards with y
    change h.frozenOutputRate j z v D y * m.d.ρ hr (x,y) =
      h.frozenOutputRate j z v U y * m.d.ρ hr (x,y)
    rcases le_or_gt (dist y x) (r₁) with hy|hy
    · have hvec : h.vectorRate j z v D y = h.vectorRate j z v U y :=
        funext fun _ => h.crude_slope_local hj z v D U _ _ (he y hy)
      rw [h.vectorRate_sensor hj,h.vectorRate_sensor hj] at hvec
      rw [frozenOutputRate,frozenOutputRate,hvec]
    rw [m.d.support hr x y (by rwa [dist_comm]),mul_zero,mul_zero]
  rw [h.rate_sensor hj,h.rate_sensor hj]
  unfold frozenRate activateRate
  simp only [ContinuousMap.coe_mk,hs]

def crudeGain (m : Method q.setup) : ℝ :=
  responseGain m * (2*(2*m.H+1+1)*(137/(10*q.setup.δ)))

theorem crudeGain_nonneg (m : Method q.setup) : 0 ≤ crudeGain m := by
  have hc := q.setup.pos
  have hh := m.pos
  have hr := responseGain_nonneg m
  unfold crudeGain
  positivity

theorem crude_mask_bound (hj : j < s.grid.k) (z : ℕ → Ω) {v : Input} {D : Op}
    {Y : ℝ} (hv : ‖v‖*s.reserve ≤ Y) (hd : ‖D‖ ≤ Y) (x : UnitTorus) :
    |h.maskRate j z v D x| ≤ crudeGain m*τ*Y := by
  have := m.pos
  refine (h.capped_rate hj z v D x).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (price_velocity hj hv hd) (by positivity))
      (responseGain_nonneg m)).trans_eq ?_)
  unfold crudeGain
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
