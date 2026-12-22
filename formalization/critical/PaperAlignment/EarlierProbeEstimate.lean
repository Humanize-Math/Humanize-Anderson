import PaperAlignment.EarlierProbePhysical
import PaperAlignment.EarlierProbeDifference

/-! Local comparison for tested derivatives at all times before the observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbeEstimateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2000000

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


variable {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}



open Board

variable {V V' : Op} {v : Input} {γ η r : ℝ} {a : UnitTorus} {k : ℕ} {h}

def earlierSlopePrice (s : Gauge W φ m B A) (j : ℕ) (v : Input) (V V' : Op) (K C : ℝ) :=
  ‖kinetic v.2.1‖ * earlierGraph s j K C + (‖V‖+‖V'‖)*(s.grid.t (j+1)*C)

theorem ProbeWindow.estimate (p : h.ProbeWindow k x z z' U K C γ η)
    (hj : j < s.grid.k) (hj' : j < k)
    (hγ : 0 ≤ γ) (hr : Real.sqrt (s.grid.t (j+1)) ≤ r)
    (hR : r ≤ R) (hU : 8*R ≤ U)
    (hη : η ≤ E) (he : Real.exp (-(γ*(R/r))) ≤ E)
    (hL : 0 ≤ L) (hp : EarlierOn x (1200*R) (V'-V) L)
    (v : Input) (ha : dist a x ≤ R/5 + 2*Real.sqrt (s.grid.t (j+1)))
    (l : Fin (m.probes (r₁)).m) :
    let S := earlierSlopePrice s j v V V' K C
    let g := (m.probes (r₁)).p l a
    |h.earlierRow hj z v V g - h.earlierRow hj z' v V' g| ≤
      2*S*E + C*(τ*C*((‖V‖+‖V'‖)*E+2*L)) ∧ |h.earlierRow hj z' v V' g| ≤ S*C := by
  intro S g
  have ht := s.grid.pos (j+1)
  have hr₁ := Real.sqrt_pos.mpr ht
  have hr' := hr₁.trans_le hr
  have hR' := hr'.trans_le hR
  obtain ⟨hg,hc,hc',hu⟩ := p j hj' hj a (by linarith only [ha,hr,hR,hU,hR']) l
  have hw := hp.compact hr₁ (by positivity)
    (by rw [dist_comm]; linarith only [ha,hr,hR,hR']) hγ hL hc
  have hx : Real.exp (-(γ*(1200*R/(r₁)/10))) ≤ E := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hγ))) he
    rw [show 1200*R/(r₁)/10 = 120*(R/(r₁)) by ring]
    exact (div_le_div_of_nonneg_left hR'.le hr₁ hr).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h₃ : ‖(V'-V) (h.selected hj z g)‖ ≤ τ*C*((‖V‖+‖V'‖)*E + 2*L) := by
    have hc₀ : 0 ≤ τ*C := (norm_nonneg _).trans hc.1
    refine hw.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hc₀)
    rw [add_comm ‖V‖]
    exact mul_le_mul (norm_sub_le _ _) hx (Real.exp_pos _).le (by positivity)
  have h₁ := h.earlier_probe_energy hj z g hg hc.1 v.2.1
  have h₂ := h.earlier_probe_energy hj z' g hg hc' v.2.1
  exact earlier_probe_difference (v:=v) (a:=Frozen.Reference.vector h hj z h.frozen_above g)
    (b:=Frozen.Reference.vector h hj z' h.frozen_above g) hc.1 hc' ht
    (hu.trans (mul_le_mul_of_nonneg_left hη ht.le)) h₁ h₂ h₃

end Room
end Gauge
end Critical.Shield.Method.Vary