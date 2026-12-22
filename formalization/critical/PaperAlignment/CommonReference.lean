import PaperAlignment.CommonMatrix

/-! A comparison of measurement matrices in the original matrix cube.
The reference can be changed without resampling the potential. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {G H : KineticMatrix} {ε t : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {y : Contact Ω β}

/-- Measurements at this physical Hamiltonian use the same zero mode.
The entrywise width leaves half the original gap. -/
structure Reference (y : Contact Ω β) where
  G : KineticMatrix
  cube : matrixCube G (1/8)
  near : ∃ (H : KineticMatrix) (hH : matrixCube H (1/8)),
    y.a = matrixHeat H hH ∧ ∀ i j, |H i j - G i j| ≤ β/256

namespace Reference
variable (p q : Reference y)

def heat := matrixHeat p.G p.cube

theorem change : ‖y.a.L y.s - p.heat.L y.s‖ ≤ β/2/y.S := by
  obtain ⟨H,hH,ha,h⟩ := p.near
  have hp := y.pos
  have hh := matrix_measurement hH p.cube y.positive (by positivity) h
  rw [← y.corr_eq,← y.corr_eq,ha]
  exact hh.trans_eq (by ring)

def operator (w : Ω) := p.heat.screened y.s (y.b.A w)

theorem solve (w : Ω) :
    ∃ R, IsDomainInverse (p.operator w) R ∧ ‖R‖ ≤ y.S/(β/2) := by
  apply y.b.solve w (p.heat.L y.s) (div_pos y.positive (half_pos y.pos))
  intro u
  let f := (u : UnitTorusL2)
  let T := y.a.L y.s - p.heat.L y.s
  have hh : (⟪T f,f⟫_ℂ).re ≤ β/2/y.S*‖f‖^2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right p.change (norm_nonneg _))) (norm_nonneg _)
  have he : (⟪y.T w u,f⟫_ℂ).re = (⟪p.operator w u,f⟫_ℂ).re + (⟪T f,f⟫_ℂ).re := by
    rw [Contact.T,operator,screened_apply,screened_apply,inner_add_left,inner_add_left]
    dsimp only [T,f]
    rw [ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re,
      Complex.add_re,Complex.add_re]
    ring
  change _ ≤ y.S/(β/2) * (⟪p.operator w u,f⟫_ℂ).re
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos y.pos)]
  have hg : β*‖f‖^2 ≤ y.S * (⟪y.T w u,f⟫_ℂ).re := y.gap w u
  rw [he] at hg
  rw [div_mul_eq_mul_div,le_div_iff₀ y.positive] at hh
  change ‖f‖^2 * (β/2) ≤ _
  linarith only [hh,hg]

def R (w : Ω) := (p.solve w).choose

theorem inverse (w : Ω) : IsDomainInverse (p.operator w) (p.R w) :=
  (p.solve w).choose_spec.1

theorem bound (w : Ω) : ‖p.R w‖ ≤ y.S/(β/2) := (p.solve w).choose_spec.2

theorem measurable : Measurable p.R :=
  y.b.inverse_measurable (p.heat.L y.s) p.inverse

theorem inverse_difference (w : Ω) :
    p.R w - q.R w = p.R w * (q.heat.L y.s - p.heat.L y.s) * q.R w := by
  ext f : 1
  let u : UnitTorusDomain := ⟨q.R w f,(q.inverse w).inDomain f⟩
  have hu : q.operator w u = f := (q.inverse w).apply_inverse f
  have hh : q.operator w u - p.operator w u =
      (q.heat.L y.s - p.heat.L y.s) (q.R w f) := by
    rw [operator,operator,screened_apply,screened_apply,add_sub_add_left_eq_sub]
    rfl
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,←hh,map_sub,(p.inverse w).inverse_apply u,hu]

theorem inverse_norm (he : 0 ≤ ε) (hd : ∀ i j, |p.G i j - q.G i j| ≤ ε) (w : Ω) :
    ‖p.R w - q.R w‖ ≤ 512*ε*y.S/β^2 := by
  have h : ‖q.heat.L y.s - p.heat.L y.s‖ ≤ 128*ε/y.S := by
    rw [norm_sub_rev,← y.corr_eq,← y.corr_eq]
    exact matrix_measurement p.cube q.cube y.positive he hd
  rw [p.inverse_difference q]
  have hp := y.pos
  have hs := y.positive
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (p.bound w) h (norm_nonneg _) (by positivity)))
    (q.bound w) (norm_nonneg _) (by positivity)).trans_eq ?_)
  field_simp
  ring

end Reference
end Critical.Shield.Reset
