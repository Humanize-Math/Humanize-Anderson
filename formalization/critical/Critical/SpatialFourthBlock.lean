import Critical.SpatialFourthPanel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthBlockInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ} {h}

theorem spread_squared (_hj : j < s.grid.k) (hi : i < j) :
    (4*((range₀)+(r₁)+2*(r₀)))^2 ≤
      (4*(m.C*(⌊A⌋₊:ℝ)+3))^2*τ := by
  have he : r₀ ≤ r₁ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi.le) _hj)
  have hc := m.size
  have hh : (4*((range₀)+(r₁)+2*(r₀))) ≤ (4*(m.C*(⌊A⌋₊:ℝ)+3))*(r₁) := by
    linarith only [he]
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (by rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le])

def blockFactor (_s : Gauge W φ m B A) (C : ℝ) :=
  2*responseGain m*q.setup.M*(4*(m.C*(⌊A⌋₊:ℝ)+3))^2*C^2

/-- Operator norm for one band of the feedback, in units of the
spatial L² norm divided by the squared radius. -/
theorem Panel.block (p : h.Panel hj z M C F) (hp : RateProbes s K)
    (hi : i < j) (Q : C(UnitTorus,ℝ)) (hρ : 0 ≤ ρ) (hQ : Crowded s j i Q ρ) :
    Spatial.Gate.energy (h.frozenRate j z 0 (s.update i Q))/τ ≤
      blockFactor s C*ρ*(Spatial.Gate.energy Q/(σ₀)) +
        2*responseGain m*(priceAt s i * ‖Q‖ * F)/τ := by
  have ht := s.grid.pos (j+1)
  have hσ := s.grid.pos (i+1)
  have he : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg hσ.le
  have hm := m.size
  have hh := responseGain_nonneg m
  have hf := p.nonneg
  have hq := energy_nn Q
  have hb := Spatial.Gate.energy_le Q (h.frozenRate j z 0 (s.update i Q)) (A:=responseGain m*(priceAt s i*C^2*ρ)) (B:=responseGain m*(priceAt s i * ‖Q‖ * F))
    (by positivity : 0 < (range₀)+(r₁)+2*(r₀)) (by positivity)
    (by positivity) (p.feedback hp hi Q hρ hQ)
  have hs := spread_squared hj hi
  refine (div_le_div_of_nonneg_right hb ht.le).trans ?_
  rw [mul_add,add_div]
  refine add_le_add ?_ (le_of_eq (by ring))
  have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity :
      0 ≤ responseGain m*(priceAt s i*C^2*ρ))) hq) (by norm_num : (0:ℝ) ≤ 2)
  refine (div_le_div_of_nonneg_right hd ht.le).trans_eq ?_
  unfold blockFactor priceAt
  rw [div_eq_iff ht.ne']
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
