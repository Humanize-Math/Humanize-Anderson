import Critical.SpatialFourthBudget
import Critical.SpatialFourthTelescope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance spatialFourthTerminalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthTerminalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

set_option Elab.async false
open Shot Spatial.Gate
variable {U V C F S : ℝ} {k i J : ℕ}

variable {q₀ ρ : ℝ}

def terminalPrice (s : Gauge W φ m B A) (C K U V S F : ℝ) (k J : ℕ) :=
  Real.sqrt C * 8 + 8*U*F +
    (k:ℝ)*(q.setup.M*C^2*wideFactor s*
      (2*FeedbackGain s C k J*(initialPrice s C U S F+k*markPrice m K U V S F)) +
      q.setup.M * motionFactor m K V U*F)

theorem PlaneCost.terminal (c : h.PlaneCost π K U V S) (hk : k ≤ s.grid.k)
    (hq : 1 ≤ q₀) (hρ : 0 ≤ ρ) (hf : 0 ≤ F)
    (hg : FeedbackGain s C k J*k*(blockFactor s C*ρ) ≤ 1/2) :
    ∀ᵐ z ∂ν₀, h.frozenGood k z → h.ActivePrefix z k J q₀ ρ →
      (∀ j, ∀ hj : j < k, h.Panel (hj.trans_le hk) z M C F) →
      ∀ j, ∀ hj : j < k, ∀ x : UnitTorus,
      ‖(h.frozenLinear (hj.trans_le hk) c.probes z x).comp (h.frozenNoise π j z)‖ ≤
        terminalPrice s C K U V S F k J := by
  obtain ⟨hu,hv,hs⟩ := c.nonneg
  have he := q.setup.nonneg
  have ht := motionFactor_nn m K hv hu
  have hd := responseGain_nonneg m
  have hw := wide_nonneg s
  have ha := block_nonneg s C
  have hI : 0 ≤ initialPrice s C U S F := by
    have := jitter_nonneg
    unfold initialPrice seedFactor
    positivity
  have hT : 0 ≤ markPrice m K U V S F := by unfold markPrice; positivity
  have hG : 0 ≤ FeedbackGain s C k J := by unfold FeedbackGain; positivity
  filter_upwards [h.solve_feedback π hk c.probes hq hρ hI hT hg (M:=M),
    h.telescope_noise π hk,h.seedSheet_version π] with z hz hy hy'
  intro hx hh hb j hj x
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by unfold terminalPrice; positivity)
  intro d hn
  have hE := hz hx hh hb d (fun i hi => c.init_cost hn.le (hy' hx.1 d) (hb i hi))
    (fun l hl i hi => c.mark_cost hi (hl.trans_le hk) hn.le hf)
  rw [ContinuousLinearMap.comp_apply,hy hx d j hj.le]
  refine (vector_price (hb j hj) c.probes x (fun i => h.incidence π i z d) _
    (fun i hi => hE i (hi.trans hj))
    (fun i hi => c.size ((hi.trans hj).trans_le hk) hn.le z)).trans ?_
  obtain ⟨he',hc'⟩ := c.bare_size hn.le
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right hc' hf)) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj.le) (by positivity))

end Room
end Gauge
end Critical.Shield.Method.Vary
