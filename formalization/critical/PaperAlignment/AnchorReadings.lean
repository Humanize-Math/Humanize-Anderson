import PaperAlignment.AnchorProjection
import PaperAlignment.PowerRealSource
import Critical.OriginResponse

/-! One inverse variation is used for both endpoint tests and plane waves.
The law is unrestricted. In particular there is no good-event indicator. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open Trajectory.FirstContact Shield.Method.Vary.Gauge.Shot
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
local notation "Op" => UnitTorusOperator

def inverseWave (k : I) := a.a.screened a.s a.a.D (plane a k)

theorem inverseWave_eq (k : I) :
    inverseWave a k = (shortAt a k : ℂ)⁻¹ • e k := by
  have hi : Function.Injective (a.a.shortGreen a.s) := by
    intro f g h
    have hu : (⟨a.a.shortGreen a.s f,a.frozen_free.inDomain _⟩ : UnitTorusDomain) =
        ⟨a.a.shortGreen a.s g,a.frozen_free.inDomain _⟩ := Subtype.ext h
    exact (a.frozen_free.apply_inverse f).symm.trans
      ((congrArg (a.a.screened a.s a.a.D) hu).trans (a.frozen_free.apply_inverse g))
  apply hi
  rw [inverseWave,a.frozen_free.inverse_apply,map_smul,a.a.shortGreen_mode]
  exact (inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (short_pos a k).ne') (e k)).symm

def wave (D : Ω → Op) (k : I) (ω : Ω) : ℝ :=
  (⟪inverseWave a k,D ω (inverseWave a k)⟫_ℂ).re

def baseWave (ω : Ω) : ℝ := (⟪e 0,a.field ω (e 0)⟫_ℂ).re

theorem wave_eq (D : Ω → Op) (k : I) (ω : Ω) :
    wave a D k ω = (shortAt a k)⁻¹ ^ 2 * (⟪e k,D ω (e k)⟫_ℂ).re := by
  rw [wave,inverseWave_eq,map_smul,inner_smul_left,inner_smul_right,
    map_inv₀,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_inv,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,sq]

variable (P : Measure Ω) (D : Ω → Op)
def fourierMean (k : I) := ∫ ω, wave a D k ω ∂P
def mass (r : ℝ) := r^2 * fourierMean a P D 0
def kinetic := slope (fourierMean a P D)
def covariance := 2 * ∫ ω, (baseWave a ω - ∫ ξ, baseWave a ξ ∂P) *
    (wave a D 0 ω - fourierMean a P D 0) ∂P

variable [HeatRatio]
def ordinary : Kernel Ω := fun p ω =>
  physicalHeatSmoothedKernel (mul_pos a.positive heatRatio_pos) (a.field ω) p
def tangent : Kernel Ω := fun p ω =>
  ⟪ratioSource a p.1,D ω (ratioSource a p.2)⟫_ℂ

theorem point_eq (p : Ends) (ω : Ω) :
    a.inversePoint (D ω) p = ((a.S^3:ℝ):ℂ) * tangent a D p ω := rfl

def meanKernel (p : Ends) := ∫ ω, tangent a D p ω ∂P
def firstExpense := F (mul_pos a.positive heatRatio_pos) (fourierMean a P D) (meanKernel a P D)
def thirdExpense := U P (ordinary a) (tangent a D)

theorem expenses_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ firstExpense a P D r ∧ 0 ≤ thirdExpense a P D r :=
  ⟨expense_nonneg hr _ _, expense_nonneg hr _ _⟩

end Critical.Tangent.Anchored
end
