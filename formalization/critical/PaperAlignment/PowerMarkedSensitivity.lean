import Critical.AnnulusFreeGradientTwinResult
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedSensitivityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Metric Tangent.Cylindrical.Local
variable {G H Z : ℝ}

theorem error_budget_wide (h : s.Room w) (hj : j < s.grid.k)
    (hh : 1/s.startTime ≤ Real.exp (6*A))
    (hl : ‖(h.channels 0 0).lift‖ ≤ Real.exp (7*A))
    (hA : 2*periodHeat4Real_uniform.choose ≤ A) (ha : 64 ≤ A)
    {ξ c : ℝ} (hξ : 22 ≤ ξ) (hc : 1 ≤ c) (hu : c ≤ Real.exp ((ξ-21)*A)) :
    h.ErrorBudget j c (Real.exp (-ξ*A)) := by
  have ht := s.grid.pos (j+1)
  have he := s.pos
  have hn := zero_le_one.trans hc
  have hs : Real.exp (-(6*A)) ≤ τ := by
    have hu := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hj)).trans hh
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ ht).mp hu
  have h₀ : 4 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,ha]
  have h₁ := mul_le_mul_of_nonneg_right hξ he.le
  constructor
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul h₀ hu hn (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans (le_trans ?_ hs)
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [h₁,he]
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul hu hl (norm_nonneg (h.channels 0 0).lift) (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans (le_trans ?_ hs)
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [h₁,he]
  · intro l hl'
    have hb : 0 ≤ layerHeat s l := kernelPrice_nn _
    have hv := twin_heat_upper s (hl'.trans hj) hh hA ha
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hu hv hb (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le))
    simp only [← Real.exp_add,Real.exp_le_exp]
    linarith only [h₁,he]

theorem ReadyPair.error_wide (a : ReadyPair s δ) (hj : j < s.grid.k)
    (p : h.PlaneCost (coord n) K (amplitudeRate φ m A) (transportRate m A) (Real.exp (6*A)))
    (hξ : 22 ≤ ξ) (hc : 1 ≤ c) (hu : c ≤ Real.exp ((ξ-21)*A)) :
    h.ErrorBudget j c (Real.exp (-ξ*A)) := by
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hl := p.lift 0 (Nat.zero_le _) 0
  refine error_budget_wide h hj p.delay (hl.trans ?_) a.heat a.scale hξ hc hu
  rw [amplitudeRate,show 7*A = A + 6*A by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (a.lift.trans he) (Real.exp_pos _).le

theorem TightAt.local_change_wide {ht : k ≤ s.grid.k}
    (p : h.TightAt ht z J K γ δ C ξ) (p' : h.TightAt ht z' J K γ δ C ξ)
    (u : ReadyPair s δ) (hg : 1 ≤ w.2.1.2.1*A)
    (hc : h.PlaneCost (coord n) K (amplitudeRate φ m A) (transportRate m A) (Real.exp (6*A)))
    (hC : 0 ≤ C) (hξ : 22 ≤ ξ) (hδ : 0 < δ)
    (hp : PairDifferential ψ 2 G) (hd : ProbeDifferential m (K^2/(10*q.setup.δ)) L)
    (hH : 0 ≤ H) (hκ : 0 < 2*κ) (hZ : 0 ≤ Z) (hN : 0 ≤ N)
    (hprice : firstPrice G L hκ H Z + pastPrice q G L hκ C H Z*N ≤ N^2)
    (hh : Real.sqrt (s.grid.t k) ≤ 1/2)
    (hz : z ∈ h.safe k) (hz' : z' ∈ h.safe k)
    (hm : h.FullMoments k z κ Z) (hm' : h.FullMoments k z' κ Z)
    (h₁ : h.Resolved n k z) (h₂ : h.Resolved n k z')
    (hE : h.EnergyBound (coord n) k I z') (hI : I ≤ w.2.1.2.1*N)
    {x : UnitTorus} {R : ℝ} (hbase : 1 ≤ c) (hl : 2*|K| * H ≤ c)
    (hu : c ≤ Real.exp ((ξ-21)*A)) (he : c = Real.exp (6*(κ/8)*(R/r)))
    (hclose : ∀ {i} (hi : i < s.grid.k), i < k → ∀ y, dist y x ≤ 2*R →
      h.ProbeClose hi z z' y H c) (d : Directions n) :
    h.LocalChange k z z' d x κ r R N := by
  have ha := nonneg_of_mul_nonneg_left (zero_le_one.trans hg) s.pos
  have hb : 1 ≤ Real.exp (δ*A) := Real.one_le_exp_iff.mpr (mul_nonneg hδ.le s.pos.le)
  have hz₀ := h.frozenSafe_good (k:=k) (z:=z) (by rwa [h.frozenSafe_eq ht])
  have hz₁ := h.frozenSafe_good (k:=k) (z:=z') (by rwa [h.frozenSafe_eq ht])
  intro l hl'
  have hj := hl'.trans_le ht
  have hτ := u.error_wide hj hc hξ hbase hu
  have hy : Real.sqrt (s.grid.t (l+1)) ≤ 1/2 :=
    (Real.sqrt_le_sqrt (s.grid.increasing hl' ht)).trans hh
  have hP := paired_on (S:=closedBall x (2*R)) p.1 hd hp (hz₀.2 l hl') (hz₁.2 l hl')
    (p.2.1.panels l hl') (p'.2.1.panels l hl') hH hbase hl hτ.vector
    (hm l hj hl') (hm' l hj hl') (fun y hy => hclose hj hl' y hy)
  have hf := hP.total hτ hκ hZ (zero_le_one.trans hp.positive) hd.nonneg measurableSet_closedBall
    ha (jitter_adjust (by linarith only [u.scale]) hg) h₁ h₂ d hE hI hN hy hb hC ht hl'
    p'.thin_band (u.number l hj) (u.small l hj) hprice
  have h₀ := zero_lt_one.trans_le hbase
  rw [neg_mul,Real.exp_neg,← he,mul_right_comm _ c⁻¹,← div_eq_mul_inv]
  exact (le_div_iff₀' h₀).mpr hf

end Room
end Gauge
end Critical.Shield.Method.Vary


