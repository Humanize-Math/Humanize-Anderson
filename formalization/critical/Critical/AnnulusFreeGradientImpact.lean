import Critical.AnnulusFreeGradientLinked

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradImpactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {γ c δ θ ξ : ℝ} {n : ℕ} {h}

/-- The inhomogeneous row left by replacing the environment of the
observation, with the input tape held fixed. This fee concerns each
individual row, before propagation through the earlier masks. -/
def MovedPrice (h : s.Room w) (k : ℕ) (z z' : ℕ → Ω) (d : Directions n) (x : UnitTorus)
    (κ r R N : ℝ) : Prop :=
  ∀ i < k, weightedEnergy (4*(κ/8)) r x (h.movedInput n z z' d i) ≤
    (w.2.1.2.1/N*‖d‖*Real.exp (-(5*(κ/8))*(R/r)))*s.grid.t (i+1)

theorem TightAt.moved {ht : k ≤ s.grid.k}
    (p : h.TightAt ht z J K γ c C ξ) (p' : h.TightAt ht z' J K γ c C ξ)
    (hc : h.PlaneCost (coord n) K (amplitudeRate φ m A) (transportRate m A) (Real.exp (6*A)))
    (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hA : 2*periodHeat4Real_uniform.choose ≤ A)
    (hκ : 0 < κ) (hκ' : 2*κ*m.C ≤ 1) (hA' : 8*κ ≤ A)
    (hd₀ : 0 ≤ δ) (hδ : δ ≤ c) (hd : δ ≤ 1)
    (hz : 1 ≤ probeMoment N θ J)
    (hb : LinkBudget s k J hκ (Real.exp (2*γ*A)^2) (Real.exp (-δ*A))
      (gatePrice m hκ C (probeMoment N θ J)))
    (hh : Real.sqrt (s.grid.t k) ≤ 1/2)
    (hm : h.FullMoments k z κ (probeMoment N θ J))
    (h₁ : h.Resolved n k z) (h₂ : h.Resolved n k z')
    (hr : 0 < r) (ht' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (hN : 1 ≤ N) (hg : 0 ≤ w.2.1.2.1) (hθ : 0 < θ)
    (he : entryCharge m hκ C (probeMoment N θ J) J ≤ N)
    (hL : Real.exp (-(κ/8)*(R/r)) ≤ 1/N^12)
    {d : Directions n} {x : UnitTorus} (hu : h.MovedPrice k z z' d x κ r R N) :
    h.gradientNearby n k z z' d x ((1/N^12)*(w.2.1.2.1*Board.gradientSize N θ)) R := by
  have hw := p.linked p' hc hC hξ hA hκ hκ' hA' hd₀ hδ hd hz hh hm
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hgt : 1 ≤ Board.gradientSize N θ := by
    unfold Board.gradientSize localCap
    exact Real.one_le_rpow hN (by positivity)
  refine hb.nearby (a:=κ/8) (I:=w.2.1.2.1/N) ht p.2.1.active.1 h₁ h₂ hw hr ?_
    (by positivity) (by positivity) ?_ hL x d hu
  · rw [abs_of_pos (by positivity : 0 < 4*(κ/8))]
    linarith only [mul_le_mul_of_nonneg_left ht' hκ.le]
  · exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ w.2.1.2.1/N)).trans
      ((le_of_eq (show N*(w.2.1.2.1/N) = w.2.1.2.1 by field_simp)).trans (le_mul_of_one_le_right hg hgt))

end Room
end Gauge
end Critical.Shield.Method.Vary
