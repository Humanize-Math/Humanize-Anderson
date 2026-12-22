import Critical.AnnulusFreeGradientEntranceReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradLinkedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem TightAt.thin_band {hk : k ≤ s.grid.k}
    (p : h.TightAt hk z J K γ c C ξ) :
    ThinPrefix s.grid (fun i => h.frozenMask i z) k (Real.exp (c*A)+2) C := by
  obtain ⟨b,_,hb,ht⟩ := p.2.2
  intro i hi y
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (ht i hi y)
  intro x hx
  obtain ⟨hd,hx⟩ := ((s.grid.tiles i).litNear_iff _ _ _ _).mp hx
  refine ((s.grid.tiles i).litNear_iff _ _ _ _).mpr ⟨hd.trans_le ?_,hx⟩
  exact mul_le_mul_of_nonneg_right (add_le_add_right hb _) (Real.sqrt_nonneg _)

theorem TightAt.linked {ht : k ≤ s.grid.k}
    (p : h.TightAt ht z J K γ c C ξ) (p' : h.TightAt ht z' J K γ c C ξ)
    (hc : h.PlaneCost (coord n) K (amplitudeRate φ m A) (transportRate m A) (Real.exp (6*A)))
    (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hA : 2*periodHeat4Real_uniform.choose ≤ A)
    (hκ : 0 < κ) (hκ' : 2*κ*m.C ≤ 1) (hA' : 8*κ ≤ A)
    (hd₀ : 0 ≤ δ) (hδ : δ ≤ c) (hd : δ ≤ 1)
    (hz : 1 ≤ probeMoment N θ J)
    (hh : Real.sqrt (s.grid.t k) ≤ 1/2)
    (hm : h.FullMoments k z κ (probeMoment N θ J)) :
    h.ActiveLinks k z z' κ (gatePrice m hκ C (probeMoment N θ J)) (Real.exp (-δ*A)) := by
  have hb : 1 ≤ Real.exp (c*A) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (hd₀.trans hδ) s.pos.le)
  refine hm.links ht hh hκ p.1 hb hC (zero_le_one.trans hz) p.thin_band p'.thin_band ?_ ?_
    p.2.1.panels
  · rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδ s.pos.le))
  · intro i hi
    refine (compression_upper s (hi.trans_le ht) hc.delay hA hκ hκ' hA' hξ).trans ?_
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hd s.pos.le]

end Room
end Gauge
end Critical.Shield.Method.Vary
