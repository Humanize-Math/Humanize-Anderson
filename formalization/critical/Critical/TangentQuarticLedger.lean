import Critical.TangentSlotSlopePower
import Critical.TangentQuarticFeedback

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticDualLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance quarticDualLedgerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance quarticDualLedgerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

set_option Elab.async false
open Shot

theorem dual_ledger (φ : UnitTorusMollifier) (m : Method q.setup) (K : ℝ)
    {ε γ θ : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) (hγ : 0 < γ)
    (ht : historyExponent m + 22 ≤ θ) (J : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w), A ≤ -w.1 →
      ∀ {k : ℕ} (hk : k ≤ s.grid.k) (_hp : RateProbes s K) {q₀ : ℝ}, 1 ≤ q₀ →
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
        (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
      ∀ᵐ z ∂ν₀, h.frozenGood k z → h.ActivePrefix z k J q₀ (Real.exp (-γ*A)) →
        (∀ j, ∀ hj : j < k, h.DualPanel (hj.trans_le hk) z A
          (Real.exp (A^(ε/2))) (Real.exp (γ/4*A)) (Real.exp (-θ*A))) →
        h.EnergyBound π k (Real.exp (A^ε)) z := by
  let d := (PlaneCost.degree J : ℝ)
  have he := tendsto_rpow_atTop (half_pos hε)
  filter_upwards [plane_universal (W:=W) (B:=B) φ m,
    PlaneCost.power_limits (W:=W) (B:=B) φ m K (half_pos hε) ht,
    eventually_ge_atTop (1:ℝ),he.eventually (eventually_ge_atTop d),
    he.eventually (eventually_ge_atTop (d/(γ/2)))] with A hc ha ho hd hd'
  intro s w h hA k hk hp q₀ hq H _ _ π hπ
  have hn := s.pos
  have hx : A^(ε/2)*A^(ε/2) = A^ε := by
    rw [← Real.rpow_add hn,add_halves]
  have hy : d*(A^(ε/2)/A) ≤ γ/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hn]
    refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' (half_pos hγ)).mp hd') (by positivity)).trans ?_
    rw [mul_assoc,hx]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le ho h₁) (half_pos hγ).le
  have hz : d*(A^(ε/2)/A) ≤ A^ε/A := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq hx) hn.le
  have hab := ha h k hk
  rw [← div_mul_cancel₀ (A^(ε/2)) hn.ne'] at hab
  have hl := (hab.fee_le J hy).1
  have hu := hab.ledger_cost J hz
  rw [div_mul_cancel₀ _ hn.ne'] at hl
  rw [div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'] at hu
  have hs : Real.exp (γ/4*A)^2*Real.exp (-γ*A) ≤ Real.exp (-(γ/2)*A) := by
    rw [sq,← Real.exp_add,← Real.exp_add]; exact le_of_eq (by congr 1;ring)
  exact (hc h hA π hπ K hp).short_ledger hk hq (Real.exp_pos _).le (Real.exp_pos _).le hs
    (Real.exp_pos _).le hl hu
    (M:=A) (F:=Real.exp (-θ*A))

end Room
end Gauge
end Critical.Shield.Method.Vary
