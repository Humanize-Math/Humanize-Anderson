import FixedMass.RareRayleighWeakPassage
import FixedMass.RareRayleighResponseLimit

/-! Physical scale conversion for the normalized Rayleigh sequence.
Here (L n) is the growing side length in rescaled coordinates. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

structure RareRayleighScales where
  L : ℕ → ℝ
  τ : ℕ → ℕ → ℝ
  η : ℕ → ℝ
  hL₀ : ∀ n, Fact (0 < L n)
  hτ₀ : ∀ j n, 0 < τ j n
  hη₀ : ∀ j, 0 < η j
  hη₁ : ∀ j, η j ≤ 1
  hL : Tendsto L atTop atTop
  hη : Tendsto η atTop (𝓝 0)
  hs : ∀ j, Tendsto (fun n => (L n)^2*τ j n) atTop (𝓝 ((η j)^2))

namespace RareRayleighScales

variable (d : RareRayleighScales)

def s (j n : ℕ) : ℝ := (d.L n)^2*d.τ j n

theorem s_pos (j n : ℕ) : 0 < d.s j n := mul_pos (sq_pos_of_pos (d.hL₀ n).out) (d.hτ₀ j n)

def mass (m : ℝ) (n : ℕ) : ℝ := m/(d.L n)^2

theorem mass_pos {m : ℝ} (hm : 0 < m) (n : ℕ) : 0 < d.mass m n :=
  div_pos hm (sq_pos_of_pos (d.hL₀ n).out)

theorem mass_lim (m : ℝ) : Tendsto (d.mass m) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp d.hL).pow 2 |>.const_mul m
  simpa only [mass,Function.comp_def,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,div_eq_mul_inv,inv_pow] using h

def baseline (n : ℕ) : ℝ := ((d.L n)^2)⁻¹

theorem baseline_pos (n : ℕ) : 0 < d.baseline n := inv_pos.mpr (sq_pos_of_pos (d.hL₀ n).out)

theorem scale_baseline (n : ℕ) : (d.L n)^2*d.baseline n = 1 :=
  mul_inv_cancel₀ (sq_pos_of_pos (d.hL₀ n).out).ne'

theorem raw_time_lim (j : ℕ) : Tendsto (d.τ j) atTop (𝓝 0) := by
  have hBase : Tendsto d.baseline atTop (𝓝 0) := by
    simpa only [baseline,Function.comp_def,inv_pow,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      using (tendsto_inv_atTop_zero.comp d.hL).pow 2
  have h := hBase.mul (d.hs j)
  rw [zero_mul] at h
  refine h.congr' (.of_forall fun n => ?_)
  change d.baseline n * ((d.L n)^2*d.τ j n) = d.τ j n
  rw [← mul_assoc,mul_comm (d.baseline n),d.scale_baseline,one_mul]

def restriction (n : ℕ) (u : EuclideanRealL2) : @PhysicalTorusL2 (d.L n) (d.hL₀ n) :=
  @rareCenteredComplexRestriction (d.L n) (d.hL₀ n) u

def periodCorrection {m : ℝ} (hm : 0 < m) (j n : ℕ) :
    @PhysicalTorusOperator (d.L n) (d.hL₀ n) :=
  @rareTorusCorrection (d.L n) (d.mass m n) (d.s j n) (d.hL₀ n) (d.mass_pos hm n) (d.s_pos j n)

def centeredCorrection {m : ℝ} (hm : 0 < m) (j n : ℕ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  @rareCenteredRealize (d.L n) (d.hL₀ n) (d.periodCorrection hm j n)

def centeredBaseline {m : ℝ} (hm : 0 < m) (n : ℕ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  @rareCenteredRealize (d.L n) (d.hL₀ n)
    (@rareTorusCorrection (d.L n) (d.mass m n) 1 (d.hL₀ n) (d.mass_pos hm n) zero_lt_one)

def periodInverse {m : ℝ} (hm : 0 < m) (U : ℕ → ℕ → UnitTorusOperator) (j n : ℕ) :
    @PhysicalTorusOperator (d.L n) (d.hL₀ n) :=
  @rareScaledScreenedInverse (d.L n) m (d.τ j n) (d.hL₀ n) hm (d.hτ₀ j n) (U j n)

def centeredInverse {m : ℝ} (hm : 0 < m) (U : ℕ → ℕ → UnitTorusOperator) (j n : ℕ) :
    EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  @rareCenteredRealize (d.L n) (d.hL₀ n) (d.periodInverse hm U j n)

def correction (j : ℕ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  rareEuclideanCorrection (sq_pos_of_pos (d.hη₀ j))

def response {m : ℝ} (hm : 0 < m) (U : ℕ → ℕ → UnitTorusOperator) (j n : ℕ)
    (e : EuclideanRealL2) : @PhysicalTorusL2 (d.L n) (d.hL₀ n) :=
  (d.periodInverse hm U j n) (d.restriction n (d.centeredCorrection hm j n e))

theorem response_eq_transport {m : ℝ} (hm : 0 < m) (U : ℕ → ℕ → UnitTorusOperator) (j n : ℕ)
    (e : EuclideanRealL2) :
    d.response hm U j n e = @rareTransportOperator (d.L n) (d.hL₀ n)
      (screenedInverse m (d.τ j n) hm (d.hτ₀ j n) (U j n) *
        freeCorrection m (d.τ j n) hm (d.hτ₀ j n)) (d.restriction n e) := by
  letI : Fact (0 < d.L n) := d.hL₀ n
  change (d.periodInverse hm U j n)
    (rareCenteredComplexRestriction (d.L n) (rareCenteredRealize (d.periodCorrection hm j n) e)) = _
  rw [show (d.periodInverse hm U j n)
      (rareCenteredComplexRestriction (d.L n) (rareCenteredRealize (d.periodCorrection hm j n) e)) =
      (d.periodInverse hm U j n * d.periodCorrection hm j n) (d.restriction n e) by
    rw [ContinuousLinearMap.mul_apply]
    exact congrArg (d.periodInverse hm U j n) (rareCenteredComplexRestriction_correction
      (d.mass_pos hm n) (d.s_pos j n) e)]
  exact congrArg (fun A : PhysicalTorusOperator (d.L n) => A (d.restriction n e))
    (rareScaledScreenedInverse_mul_correction (d.L n) hm (d.hτ₀ j n) (U j n))

end RareRayleighScales
end FixedMass
