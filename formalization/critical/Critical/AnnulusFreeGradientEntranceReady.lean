import Critical.AnnulusFreeGradientBands
import Critical.AnnulusFreeGradientReserve
import Critical.AnnulusFreeGradientDegree
import Critical.AnnulusFreeGradientEarlyBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradEntranceReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot Screen.CutHeat Tangent.Cylindrical.Channel
variable {γ c δ θ ξ : ℝ} {n : ℕ} [NeZero n] {h}

theorem TightAt.rates {hk : k ≤ s.grid.k}
    (p : h.TightAt hk z J K γ c C ξ)
    (hu : 1 ≤ w.2.1.2.1 * A)
    (hc : h.PlaneCost (coord n) K (amplitudeRate φ m A) (transportRate m A) (Real.exp (6*A)))
    (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hA : 2*periodHeat4Real_uniform.choose ≤ A)
    (hL : sizeRate φ + sizeRate m.d.φ ≤ A) (hR : responseGain m ≤ A)
    (hκ : 0 < κ) (hκ' : 2*κ*m.C ≤ 1) (hA' : 8*κ ≤ A)
    (hδ : δ ≤ c) (hd : δ ≤ 1)
    (hn : N ≤ A)
    (hz : 1 ≤ probeMoment N θ J)
    (hup : ∀ a g : ℝ, N ≤ a → 1 ≤ g*a →
      entryCharge m hκ C (probeMoment N θ J) J *
        (entrancePrice m hκ (probeMoment N θ J) a g * aperture m (κ/8)) ≤
          g*Board.gradientSize N θ)
    (hb : LinkBudget s k J hκ (Real.exp (2*γ*A)^2) (Real.exp (-δ*A))
      (gatePrice m hκ C (probeMoment N θ J)))
    (ht : Real.sqrt (s.grid.t k) ≤ 1/2) (hr : 0 < r)
    (hr' : Real.sqrt (s.grid.t k) ≤ 2*r) (hε : h.data.i.ε * φ.radius ≤ r)
    (hn' : k < n)
    (hresolve : h.Resolved n k z)
    (hm : h.FullMoments k z κ (probeMoment N θ J))
    (L : ℝ) :
    h.EnergyBound (coord n) k (w.2.1.2.1*Board.gradientSize N θ) z ∧
      h.beamLedger n k z (κ/8) r (w.2.1.2.1*Board.gradientSize N θ) L := by
  obtain ⟨hp,hp',b,hb₀,hb₁,hthin⟩ := p
  refine hm.prices hk ht hp hb₀ hC (zero_le_one.trans hz) hthin ?_ ?_ ?_
    hp'.panels hp'.active.1 hb hresolve hn' hc.strength hr (by positivity) ?_ hε hr' L
    (hup _ _ hn hu)
  · rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hδ s.pos.le)).trans hb₁)
  · intro i hi
    refine (compression_upper s (hi.trans_le hk) hc.delay hA hκ hκ' hA' hξ).trans ?_
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hd s.pos.le]
  · intro i hi
    exact h.early_upper (hi.trans_le hk) hc.delay (hc.lift 0 (Nat.zero_le _) 0) hL hR
      hκ hκ' hA' hξ
  rw [abs_of_pos (by positivity : 0 < 4*(κ/8))]
  linarith only [mul_le_mul_of_nonneg_left hr' hκ.le]

end Room
end Gauge
end Critical.Shield.Method.Vary
