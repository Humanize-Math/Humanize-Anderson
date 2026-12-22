import Critical.AnnulusFreeGradientSeedVector
import Critical.AnnulusFreeGradientCutTilt
import Critical.AnnulusFreeGradientRemainder

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradSeedChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot Shot.Backheat
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

variable {Z b H₀ : ℝ} {hj : j < s.grid.k} {h}

def earlyPrice (m : Method q.setup) (hk : 0 < κ) (Z : ℝ) :=
  responseGain m * (Real.exp (2*κ)*seedUnit (by positivity : 0 < 2*κ) Z)

def earlyError (s : Gauge W φ m B A) (κ F : ℝ) :=
  responseGain m * (Real.exp (κ*rangeFactor s)*F)

theorem earlyPrice_nonneg (m : Method q.setup) (hk : 0 < κ) (hz : 0 ≤ Z) :
    0 ≤ earlyPrice m hk Z := by
  have := responseGain_nonneg m
  unfold earlyPrice seedUnit
  positivity

theorem Panel.seed_charge (p : h.Panel hj z M H₀ F) (hp : RateProbes s K)
    (hk : 0 < κ) (hz : 0 ≤ Z)
    (hr : 0 < r) (ha : |a| * (r₁) ≤ κ*r)
    (Q : C(UnitTorus,ℝ)) (c : UnitTorus)
    (hv : ∀ x l, ScaledEighth (h.selected hj z ((m.probes (r₁)).p l x)) x
      (2*κ) (r₁) (Z*(r₁)^4)) :
    weightedEnergy a r c (h.frozenRate j z 0 (perturbing Q)) ≤
      earlyPrice m hk Z * Real.sqrt (decayVolume hk)*τ * weightedEnergy a r c Q +
      earlyError s κ F * ‖tilt a r c Q‖ := by
  have hf := p.nonneg
  have hg := responseGain_nonneg m
  have he : 0 ≤ earlyError s κ F := by unfold earlyError; positivity
  have ht := s.grid.pos (j+1)
  have hs := Real.sqrt_pos.mpr ht
  have hk' : 0 < 2*κ := by positivity
  rw [← tilt_energy,← tilt_energy a]
  conv_rhs => rw [← Real.sq_sqrt ht.le]
  refine gradient_schur hk hs (earlyPrice_nonneg m hk hz)
    (mul_nonneg he (norm_nonneg _)) _ _ ?_
  intro x
  let e := Real.exp (-a*(dist x c/r))
  let D := Real.exp (2*κ) * weightedEnergy κ (r₁) x (tilt a r c Q) * seedUnit hk' Z +
    Real.exp (κ*rangeFactor s) * ‖tilt a r c Q‖ * F
  have he' : 0 < e := Real.exp_pos _
  have hD : 0 ≤ D := by
    have := Spatial.Fourth.bill_nn κ (r₁) x (tilt a r c Q)
    unfold D seedUnit
    positivity
  change |e * h.frozenRate j z 0 (perturbing Q) x| ≤ _
  rw [abs_mul,abs_of_pos he']
  refine (mul_le_mul_of_nonneg_left (h.frozen_local_sensor _ _ _
    (div_nonneg hD he'.le) x ?_) he'.le).trans_eq ?_
  · intro y hy
    rw [le_div_iff₀' he']
    refine (mul_le_mul_of_nonneg_left (p.seed_vector hp hk' hz Q y (hv y)) he'.le).trans ?_
    unfold D
    rw [mul_add,←mul_assoc,←mul_assoc e _ F]
    apply add_le_add
    · refine mul_le_mul_of_nonneg_right ?_ (by unfold seedUnit; positivity)
      refine (mul_le_mul_of_nonneg_left (shifted_energy hk'.le hs hy Q) he'.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (tilt_kernel hs hr ha c x Q) (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ hf
    exact tilt_cut_bound hs hr ha hk.le (by unfold rangeFactor; linarith only [hs]) hy Q
  unfold earlyPrice earlyError D
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
