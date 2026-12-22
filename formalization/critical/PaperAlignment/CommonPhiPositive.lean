import PaperAlignment.CommonPhiTransfer

/-! Identification of the norm of the density with its real part.
This yields nonnegativity and the physical L¹ estimate without any
pointwise estimates of oscillatory sums. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiPositiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

variable (hG : matrixCube G (1/8)) (hσ : 0 < σ)
include hG hσ

theorem density_nonnegative (x : UnitTorus) : ‖density G σ x‖ = (density G σ x).re := by
  let K := density G σ
  have hc : Continuous K := density_continuous hG hσ
  let f : C(UnitTorus,ℂ) := ⟨fun z => (‖K z‖:ℂ)-conj (K z),
    (Complex.continuous_ofReal.comp hc.norm).sub (Complex.continuous_conj.comp hc)⟩
  have hm (z) : (f z).re = ‖K z‖ - (K z).re := by simp [f]
  have hp (z) : 0 ≤ (f z).re := by rw [hm];exact sub_nonneg.mpr (Complex.re_le_norm _)
  let F (z : UnitTorus) := ‖K z‖*(f z).re
  have hF : Continuous F := hc.norm.mul (Complex.continuous_re.comp f.continuous)
  have he (z) : F z = -(K z*f z).re := by
    change ‖K z‖*(f z).re = -(K z*((‖K z‖:ℂ)-conj (K z))).re
    rw [hm,mul_sub (K z),Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_conj']
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  have hi := (hc.mul f.continuous).integrable_of_hasCompactSupport
    (μ:=(volume : Measure UnitTorus)) (HasCompactSupport.of_compactSpace _)
  have hu : (∫ z, F z) ≤ 0 := by
    simp_rw [he]
    rw [integral_neg,show (∫ z, (K z*f z).re) = (∫ z, K z*f z).re from integral_re hi,
      show (∫ z, K z*f z) = _ from transfer hG hσ f]
    let μ := (basis hG).law hσ
    have hh : Integrable (fun y => f (-torusProjection4 1 y)) μ := by
      refine (integrable_const ‖f‖).mono' (Measurable.aestronglyMeasurable ?_)
        (.of_forall fun _ => f.norm_coe_le_norm _)
      exact f.continuous.measurable.comp
        (show Continuous (torusProjection4 1) by unfold torusProjection4;fun_prop).neg.measurable
    rw [show (∫ y, f (-torusProjection4 1 y) ∂μ).re = ∫ y, (f (-torusProjection4 1 y)).re ∂μ from
      (integral_re hh).symm]
    exact neg_nonpos.mpr (integral_nonneg fun _ => hp _)
  have hnn : ∀ z, 0 ≤ F z := fun z => mul_nonneg (norm_nonneg _) (hp z)
  have hz : F =ᵐ[(volume : Measure UnitTorus)] fun _ => 0 :=
    (integral_eq_zero_iff_of_nonneg hnn (hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).mp (le_antisymm hu (integral_nonneg hnn))
  have hx : ‖K x‖*(f x).re = 0 := congrFun (Measure.eq_of_ae_eq hz hF continuous_const) x
  rw [hm,mul_eq_zero] at hx
  rcases hx with hx|hx
  · change ‖K x‖ = (K x).re
    rw [norm_eq_zero.mp hx]
    simp
  exact sub_eq_zero.mp hx

#print axioms density_nonnegative
end Critical.Shield.Prescribed.Phi
end

/-! Exact row and column estimates for the physical torus kernel. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

variable (hG : matrixCube G (1/8)) (ht : 0 < t) (hn : 0 < n)
include hG ht hn

theorem physical_loss (hu : t ≤ 1) :
    (∫ z, ‖density G (t/n^2) z - density G (t/n^2) z*(radial t z:ℂ)‖) ≤ loss n := by
  let f : C(UnitTorus,ℂ) := ⟨fun z => ((1-radial t z:ℝ):ℂ),
    Complex.continuous_ofReal.comp (continuous_const.sub (radial_continuous t))⟩
  let K := density G (t/n^2)
  have he (z : UnitTorus) : ‖K z - K z*(radial t z:ℂ)‖ = (K z*f z).re := by
    have hh : K z-K z*(radial t z:ℂ) = K z*f z := by
      simp only [f,ContinuousMap.coe_mk,Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one]
    rw [hh,norm_mul,show f z = ((1-radial t z:ℝ):ℂ) from rfl,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (radial_range t z).2),Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      show ‖K z‖ = _ from density_nonnegative hG (heatTime ht hn) z]
  have hi := ((density_continuous hG (heatTime ht hn)).mul f.continuous).integrable_of_hasCompactSupport
    (μ:=(volume : Measure UnitTorus)) (HasCompactSupport.of_compactSpace _)
  change (∫ z, ‖K z - K z*(radial t z:ℂ)‖) ≤ _
  simp_rw [he]
  rw [show (∫ z, (K z*f z).re) = (∫ z, K z*f z).re from integral_re hi,
    show (∫ z, K z*f z) = _ from transfer hG (heatTime ht hn) f]
  simp only [f,ContinuousMap.coe_mk,radial_neg]
  rw [integral_complex_ofReal,Complex.ofReal_re]
  exact (basis hG).discarded hG ht hu hn

#print axioms physical_loss
end Critical.Shield.Prescribed.Phi
