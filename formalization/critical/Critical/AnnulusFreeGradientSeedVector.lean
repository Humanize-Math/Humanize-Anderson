import Critical.AnnulusFreeGradientProbe
import Critical.SpatialFourthMultiplier

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradSeedVectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def seedUnit (hk : 0 < κ) (Z : ℝ) :=
  Real.sqrt (Real.sqrt (baseVolume hk)) * Z

theorem seed_weight (hk : 0 < κ) (hr : 0 < r) (hz : 0 ≤ Z) :
    Real.sqrt (baseMoment hk r (Z*r^4)) = seedUnit hk Z * r^2 := by
  have hv : 0 ≤ baseVolume hk := decayVolume_nn _
  have he : Real.sqrt ((Z*r)^4) = (Z*r)^2 := by
    rw [show (Z*r)^4 = ((Z*r)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  unfold baseMoment seedUnit
  rw [show Z*r^4/r^3 = Z*r by field_simp; ring,he,Real.sqrt_mul hv,
    show r^4 = (r^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),
    Real.sqrt_mul (Real.sqrt_nonneg _),Real.sqrt_sq hr.le]
  ring

theorem Panel.seed_vector (p : h.Panel hj z M H₀ F) (hp : RateProbes s K)
    (hk : 0 < κ) (hz : 0 ≤ Z)
    (Q : C(UnitTorus,ℝ)) (x : UnitTorus)
    (hv : ∀ l, ScaledEighth (h.selected hj z ((m.probes (r₁)).p l x)) x
      κ (r₁) (Z*(r₁)^4)) :
    ‖h.frozenVectorRate j z 0 (perturbing Q) x‖ ≤
      weightedEnergy κ (r₁) x Q * seedUnit hk Z +
        ‖Spatial.Gate.cut x (range₀) (r₁) Q‖ * F := by
  let P := Spatial.Gate.cut x (range₀) (r₁) Q
  have ht := s.grid.pos (j+1)
  have he := Real.sqrt_pos.mpr ht
  have hf := p.nonneg
  have hw := Spatial.Fourth.bill_nn κ (r₁) x Q
  rw [h.cut_seed hj hp,pi_norm_le_iff_of_nonneg (by unfold seedUnit; positivity)]
  intro l
  obtain ⟨ε,r,c,hf'⟩ := p.test x l
  rw [Real.norm_eq_abs]
  refine (c.compressed (perturbing P)).trans (add_le_add ?_ ?_)
  · have hh := (hv l).heat (s:=s) (k:=j+1) hj he (by linarith only [he]) hk
    have hu := weighted_insertion hk.le he hh.1 hh.1 P
    rw [dist_self,zero_div,mul_zero,Real.exp_zero,mul_one,seed_weight hk he hz,
      Real.sq_sqrt ht.le] at hu
    rw [div_le_iff₀ ht]
    refine hu.trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (weighted_cut_le Q)
      (by unfold seedUnit; positivity)) ht.le
  refine (mul_le_mul_of_nonneg_left hf' (norm_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right ((torusMultiplication_norm_le _).trans
    ((ContinuousMap.norm_le _ (norm_nonneg P)).mpr fun y => by
      change ‖(P y : ℂ)‖ ≤ ‖P‖
      rw [Complex.norm_real]
      exact P.norm_coe_le_norm y)) hf

end Room
end Gauge
end Critical.Shield.Method.Vary
