import Critical.AnnulusFreeGradientTwinTotal
import Critical.AnnulusFreeGradientTwinWindow
import Critical.AnnulusFreeGradientPolynomial
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinResultFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem TightAt.local_change {ht : k ≤ s.grid.k}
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
    (hu : c ≤ Real.exp A) (he : c = Real.exp (6*(κ/8)*(R/r)))
    (hclose : ∀ {i} (hi : i < s.grid.k), i < k → ∀ y, dist y x ≤ 2*R →
      h.ProbeClose hi z z' y H c) (d : Directions n) :
    h.LocalChange k z z' d x κ r R N := by
  have ha := nonneg_of_mul_nonneg_left (zero_le_one.trans hg) s.pos
  have hb : 1 ≤ Real.exp (δ*A) := Real.one_le_exp_iff.mpr (mul_nonneg hδ.le s.pos.le)
  have hz₀ := h.frozenSafe_good (k:=k) (z:=z) (by rwa [h.frozenSafe_eq ht])
  have hz₁ := h.frozenSafe_good (k:=k) (z:=z') (by rwa [h.frozenSafe_eq ht])
  intro l hl'
  have hj := hl'.trans_le ht
  have hτ := u.error hj hc hξ hbase hu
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
