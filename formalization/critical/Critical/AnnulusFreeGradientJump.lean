import Critical.AnnulusFreeGradientTrial
import Critical.AnnulusFreeGradientDimensions
import Critical.AnnulusPointRestart

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Cylindrical.Channel

theorem pulse_jump_eq (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : UnitTorusOperator)
    (p : UnitTorus × UnitTorus) :
    ‖Reading.jump a z T p‖ = a.S^3 * ‖physicalHeatSmoothedKernel
      (show 0 < a.S/16 by linarith only [a.positive]) (sandwiched a z T) p‖ := by
  have hp := a.positive
  rw [sandwiched_norm,Reading.jump,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (by positivity),← inner_conj_symm,Complex.norm_conj,div_eq_mul_inv,mul_assoc]
  rfl

theorem jump_bound (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {κ r C b G Z Y : ℝ} (hκ : 0 < κ),
      0 < r → r ≤ 1/2 → a.S = r^2 → Real.sqrt (s.grid.t k) ≤ 2*r →
      1 ≤ b → (k:ℝ) ≤ b → 0 ≤ C → 0 ≤ G → 0 ≤ Z → 0 ≤ Y →
      columnAllowance q.setup hκ C G Z ≤ Y → 0 ≤ w.2.1.2.1 →
      ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C →
      h.EnergyBound (coord n) k (w.2.1.2.1*G) z →
      (∀ x, ScaledEighth (column a z (show 0 < a.S/16 by linarith only [a.positive]) x)
        x (4*κ) r Z) →
      ∀ d p, ‖Reading.jump a z (h.jointRate (coord n) k z d) p‖ ≤
        w.2.1.2.1 * Y * ‖d‖ := by
  filter_upwards [h.gradient_kernel (coord n) hk] with z hq
  intro hs a κ r C b G Z Y hκ hr hu ha ht hb hb' hc hG hZ hY hp hg hthin hE hcol d p
  let ht' : 0 < a.S/16 := by linarith only [a.positive]
  have hκ' : 0 < 4*κ := by positivity
  let U := baseMoment hκ' r Z
  let T := smoothingMoment (4*κ) r Z
  have hheat (x : UnitTorus) : HeatedColumn s k (column a z ht' x) x (4*κ) r U T :=
    (hcol x).heat hk hr ht hκ'
  have hv := hq hs d a ht' hκ.le hr
    (h.charged_columns hk hr hu hb hc hthin hκ hheat) p
  have hm := h.normalized_fee (U:=U) (T:=T) hk hr hb hb' hc ht hκ' (mul_nonneg hg hG) hE d p.2
  have hd := dimension_fee q.setup hκ hr hu ha hZ hg hc hY hp
  have hs' : (a.base^2)⁻¹ * plainPrice q.setup hκ' r C T U w.2.1.2.1 (w.2.1.2.1*G) ≤
      w.2.1.2.1*Y/r^6 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hd
    exact add_le_add (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))) (Real.sqrt_nonneg _))
      le_rfl
  have he : Real.exp (-(8*κ)*(dist p.1 p.2/r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hκ])
      (div_nonneg dist_nonneg hr.le))
  rw [pulse_jump_eq]
  have h₁ := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (a.base^2)⁻¹)
  have he' := mul_le_mul_of_nonneg_right hs' (norm_nonneg d)
  rw [mul_assoc] at he'
  have h₂ := hv.trans ((mul_le_mul_of_nonneg_right (h₁.trans he') (Real.exp_pos _).le).trans
    (mul_le_of_le_one_right (by positivity) he))
  refine (mul_le_mul_of_nonneg_left h₂ (pow_nonneg a.positive.le 3)).trans_eq ?_
  rw [ha]
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
