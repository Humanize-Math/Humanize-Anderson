import Critical.AnnulusFreeGradientTwinMix
import Critical.AnnulusFreeGradientTwinBasis
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinNearbyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}


variable {c T : ℝ}

private theorem normalize_probe {t : ℝ} (ht : 0 < t)
    (hc : 1 ≤ c) (hk : 2*|K| * T ≤ c) (hf : 4*c*F ≤ t) :
    |K| * (T/c^8) + 2*(F/t) ≤ 1/c := by
  have hc' := zero_lt_one.trans_le hc
  have h₁ : |K| * (T/c^8) ≤ 1/(2*c) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine le_trans ?_ (pow_le_pow_right₀ hc (by decide : 2 ≤ 8))
    linarith only [mul_le_mul_of_nonneg_right hk hc'.le]
  have h₂ : 2*(F/t) ≤ 1/(2*c) := by
    rw [← mul_div_assoc,div_le_div_iff₀ ht (by positivity)]
    linarith only [hf]
  exact (add_le_add h₁ h₂).trans_eq (by
    rw [← add_div,div_eq_div_iff (by positivity) hc'.ne'];ring)

theorem ProbeClose.pair (a : h.ProbeClose hj z z' x T c)
    (hp : RateProbes s K) (hd : ProbeDifferential m (K^2/(δ₀)) L)
    (ha : PairDifferential ψ 2 G) (hz : h.FrozenClean j z) (hz' : h.FrozenClean j z')
    (p : h.Panel hj z M C F) (p' : h.Panel hj z' M C F)
    (hT : 0 ≤ T) (hc : 1 ≤ c) (hk : 2*|K| * T ≤ c) (hf : 4*c*F ≤ τ) :
    h.SensorPair hj z z' x K M C F G L c := by
  have ht := s.grid.pos (j+1)
  have hc' := zero_lt_one.trans_le hc
  have hv (y : UnitTorus) (hy : dist y x ≤ r₁) :
      ‖h.frozenVector j z y-h.frozenVector j z' y‖ ≤ 1/c := by
    refine le_trans (p.probe_pair p' y (abs_nonneg K) (by positivity : 0 ≤ T/c^8)
      (fun l => (hp j hj y l).trans (le_abs_self K)) ?_) (normalize_probe ht hc hk hf)
    intro l f
    rw [← mul_div_assoc,le_div_iff₀' (by positivity),mul_comm (s.grid.t _)]
    exact a.compare y hy l
  exact ⟨hp,ha,hd,p,p',hc,a.input,drive_pair hj hp hd hz hz'
    (by positivity) x a.input hv,hv⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
