import Critical.SpatialFourthMultiplier

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Panel.initial_gate (p : h.Panel hj z M C F) (hp : RateProbes s K)
    (Q : C(UnitTorus,ℝ)) (x : UnitTorus) :
    ‖h.frozenVectorRate j z 0 (perturbing Q) x‖ ≤
      Real.sqrt C * Spatial.Gate.mass x (range₀) (r₁) Q + ‖Q‖ * F := by
  have ht := s.grid.pos (j+1)
  have hm := mass_nn x (range₀) (r₁) Q
  have hf := p.nonneg
  rw [h.cut_seed hj hp,pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  obtain ⟨ε,r,c,hf'⟩ := p.test x l
  rw [Real.norm_eq_abs]
  refine (c.compressed _).trans (add_le_add ?_ ?_)
  · have hh := c.localize.power.quadratic _ hm (cut_l2 x (range₀) (Real.sqrt_pos.mpr ht) Q)
    refine (div_le_div_of_nonneg_right hh ht.le).trans_eq ?_
    rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq ht.le,div_eq_iff ht.ne']
    ring
  · exact mul_le_mul (perturbing_norm _ _ _ Q) hf'
      (by have hd := q.setup.pos; have hr := c.hr; unfold entryBound; positivity) (norm_nonneg Q)

theorem Panel.initial_feedback (p : h.Panel hj z M C F) (hp : RateProbes s K)
    (Q : C(UnitTorus,ℝ)) (x : UnitTorus) :
    |h.frozenRate j z 0 (perturbing Q) x| ≤
      responseGain m * Real.sqrt C * Spatial.Gate.mass x ((range₀)+(r₁)) (r₁) Q +
        responseGain m * (‖Q‖ * F) := by
  have hm := mass_nn x ((range₀)+(r₁)) (r₁) Q
  have hf := p.nonneg
  rw [mul_assoc (responseGain m),← mul_add]
  refine h.frozen_local_sensor _ _ _ (by positivity) x ?_
  intro y hy
  exact (p.initial_gate hp Q y).trans
    (add_le_add (mul_le_mul_of_nonneg_left (mass_close x y Q hy) (by positivity)) le_rfl)

def seedFactor (_s : Gauge W φ m B A) (C : ℝ) :=
  2*responseGain m*(4*(m.C*(⌊A⌋₊:ℝ)+3))^2*Real.sqrt C

theorem Panel.initial_block (p : h.Panel hj z M C F) (hp : RateProbes s K)
    (Q : C(UnitTorus,ℝ)) :
    Spatial.Gate.energy (h.frozenRate j z 0 (perturbing Q))/τ ≤
      seedFactor s C * Spatial.Gate.energy Q + 2*responseGain m*(‖Q‖*F)/τ := by
  have ht := s.grid.pos (j+1)
  have hm := m.size
  have hh := responseGain_nonneg m
  have hf := p.nonneg
  have hb := Spatial.Gate.energy_le Q (h.frozenRate j z 0 (perturbing Q))
    (A:=responseGain m * Real.sqrt C) (B:=responseGain m * (‖Q‖*F))
    (by positivity : 0 < (range₀)+(r₁)+2*(r₁)) (by positivity)
    (by positivity) (p.initial_feedback hp Q)
  have he : (4*((range₀)+(r₁)+2*(r₁)))^2 = (4*(m.C*(⌊A⌋₊:ℝ)+3))^2*τ := by
    calc
      _ = ((4*(m.C*(⌊A⌋₊:ℝ)+3))*(r₁))^2 := by ring
      _ = _ := by rw [mul_pow,Real.sq_sqrt ht.le]
  refine (div_le_div_of_nonneg_right hb ht.le).trans_eq ?_
  rw [he,div_eq_iff ht.ne',add_mul,div_mul_cancel₀ _ ht.ne']
  unfold seedFactor
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
