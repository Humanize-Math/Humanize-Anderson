import Critical.SpatialFourthResolvedSensors

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialFourthLedgerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthLedgerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

def EnergyBound (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2) (k : ℕ)
    (D : ℝ) (z : ℕ → Ω) : Prop :=
  ∀ d : H, ‖d‖ ≤ 1 → Spatial.Gate.energy (h.seedSheet π d) ≤ 8 ∧
    (∀ i < k, Spatial.Gate.energy (h.incidence π i z d) ≤ D*s.grid.t (i+1)) ∧
    ∀ l ≤ k, h.frozenNoise π l z d = perturbing (h.seedSheet π d) +
      ∑ i ∈ Finset.range l, s.update i (h.incidence π i z d)

theorem PlaneCost.Allowance.ledger_cost {a γ : ℝ}
    (p : PlaneCost.Allowance s (Real.exp (a*A)) C K U V S F k)
    (J : ℕ) (hγ : (PlaneCost.degree J : ℝ)*a ≤ γ) :
    2*FeedbackGain s C k J*(initialPrice s C U S F+k*markPrice m K U V S F) ≤
      Real.exp (γ*A) := by
  have hh : Real.exp (a*A)^PlaneCost.degree J ≤ Real.exp (γ*A) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hγ s.pos.le
  have hr := ((p.num.mul (p.budget (J:=J))).mul (p.load.add (p.count.mul p.mark) p.two))
  exact (hr.extend p.two (show _ ≤ PlaneCost.degree J by unfold PlaneCost.degree; omega)).le.trans hh

theorem PlaneCost.ledger {q₀ ρ D : ℝ}
    (c : h.PlaneCost π K U V S) (hk : k ≤ s.grid.k)
    (hq : 1 ≤ q₀) (hρ : 0 ≤ ρ) (hf : 0 ≤ F)
    (hg : FeedbackGain s C k J*k*(blockFactor s C*ρ) ≤ 1/2)
    (hd : 2*FeedbackGain s C k J*(initialPrice s C U S F+k*markPrice m K U V S F) ≤ D) :
    ∀ᵐ z ∂ν₀, h.frozenGood k z → h.ActivePrefix z k J q₀ ρ →
      (∀ j, ∀ hj : j < k, h.Panel (hj.trans_le hk) z M C F) →
      h.EnergyBound π k D z := by
  obtain ⟨hu,hv,hs⟩ := c.nonneg
  have he := q.setup.nonneg
  have ht := motionFactor_nn m K hv hu
  have hu' := responseGain_nonneg m
  have hI : 0 ≤ initialPrice s C U S F := by
    have := jitter_nonneg
    unfold initialPrice seedFactor
    positivity
  have hT : 0 ≤ markPrice m K U V S F := by unfold markPrice; positivity
  filter_upwards [h.solve_feedback π hk c.probes hq hρ hI hT hg (M:=M),
    h.telescope_noise π hk,h.seedSheet_version π] with z hz hy hy'
  intro hx hh hb d hn
  have hE := hz hx hh hb d (fun i hi => c.init_cost hn (hy' hx.1 d) (hb i hi))
    (fun l hl i hi => c.mark_cost hi (hl.trans_le hk) hn hf)
  exact ⟨(c.bare_size hn).1,fun i hi => (div_le_iff₀ (s.grid.pos _)).mp ((hE i hi).trans hd),
    hy hx d⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
