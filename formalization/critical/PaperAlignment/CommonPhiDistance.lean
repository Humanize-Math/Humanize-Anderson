import PaperAlignment.CommonPhiMoment
import PaperAlignment.CommonPhiPositive

/-! The second moment is taken in the actual periodic metric. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiDistanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}


theorem projection_square (x : X) :
    ‖torusProjection4 1 x‖^2 ≤ ∑ j : Fin 4, (x j)^2 := by
  let S := ∑ j : Fin 4, (x j)^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ‖torusProjection4 1 x‖^2 ≤ S
  rw [← Real.le_sqrt (norm_nonneg _) hs]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro j
  change ‖(x j : AddCircle (1:ℝ))‖ ≤ _
  have he : ‖(x j : AddCircle (1:ℝ))‖ ≤ |x j| := by
    rcases le_total |x j| (|(1:ℝ)|/2) with hh|hh
    · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 hh).le
    exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans hh
  refine he.trans (Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs]
  exact Finset.single_le_sum (f:=fun i => (x i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem scalar_transfer (hG : matrixCube G (1/8)) (hσ : 0 < σ)
    (f : UnitTorus → ℝ) (hf : Continuous f) :
    (∫ z, ‖density G σ z‖ * f z) =
      ∫ x, f (-torusProjection4 1 x) ∂(basis hG).law hσ := by
  let F : C(UnitTorus,ℂ) := ⟨fun z => (f z:ℂ),Complex.continuous_ofReal.comp hf⟩
  have he (z : UnitTorus) : ‖density G σ z‖*f z = (density G σ z*F z).re := by
    simp only [F,ContinuousMap.coe_mk,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,density_nonnegative hG hσ]
  have hi := ((density_continuous hG hσ).mul F.continuous).integrable_of_hasCompactSupport
    (μ:=(volume : Measure UnitTorus)) (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  rw [show (∫ z, (density G σ z*F z).re) = (∫ z, density G σ z*F z).re from integral_re hi,
    transfer hG hσ F]
  simp only [F,ContinuousMap.coe_mk]
  rw [integral_complex_ofReal,Complex.ofReal_re]

theorem density_mass (hG : matrixCube G (1/8)) (hσ : 0 < σ) :
    (∫ z, ‖density G σ z‖) = 1 := by
  simpa using scalar_transfer hG hσ (fun _ => 1) continuous_const

theorem density_second (hG : matrixCube G (1/8)) (hσ : 0 < σ) :
    (∫ z, ‖density G σ z‖ * ‖z‖^2) ≤ 16*σ := by
  rw [scalar_transfer hG hσ (fun z => ‖z‖^2) (by fun_prop)]
  simp only [norm_neg]
  have hi (j : Fin 4) (_ : j ∈ Finset.univ) := ((basis hG).second hσ hG j).1
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_finset_sum _ hi) (.of_forall projection_square)).trans ?_
  rw [integral_finset_sum _ hi]
  refine (Finset.sum_le_sum (fun j _ => ((basis hG).second hσ hG j).2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num <;> ring

#print axioms density_second
end Critical.Shield.Prescribed.Phi
