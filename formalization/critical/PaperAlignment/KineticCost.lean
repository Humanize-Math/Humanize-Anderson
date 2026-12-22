import PaperAlignment.KineticTightStrong
import Critical.AlarmCorrectionTests

/-! Uniform control of the correction applied to weakly convergent tight vectors. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionBillBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100


variable {B : KineticMatrix} (h : B.det ≠ 0) {w : ℕ → Window} {s : ℕ → ℝ}
  {A : ℕ → KineticMatrix} {σ C : ℝ} {v : H}


variable {u : ℕ → UnitTorusL2}


theorem compare_cost (a : RealAxis.HeatSymbol) {r : ℝ} (hr : 0 < r)
    (u g : UnitTorusL2) :
    r*(⟪Screen.corr a r u,u⟫_ℂ).re ≤ ‖g‖^2 +
      r*‖Screen.corr a r (u-g)‖*(‖u‖+‖g‖) := by
  let T := Screen.corr a r
  have he : ⟪T (u-g),g⟫_ℂ = ⟪u-g,T g⟫_ℂ := RealAxis.HeatSymbol.sym_L _ _ _ _
  have hx := (Complex.re_le_norm ⟪T (u-g),u⟫_ℂ).trans (norm_inner_le_norm _ _)
  have hy := (Complex.re_le_norm ⟪T (u-g),g⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [map_sub,inner_sub_left,Complex.sub_re] at hx
  rw [he,inner_sub_left,Complex.sub_re,← inner_conj_symm u (T g),Complex.conj_re,
    ← inner_conj_symm g (T g),Complex.conj_re] at hy
  have hz : r*(⟪T g,g⟫_ℂ).re ≤ ‖g‖^2 := by
    refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (T.le_of_opNorm_le (TestingScale.corr_size a hr) g) (norm_nonneg _)))) hr.le).trans_eq ?_
    field_simp
    <;> ring
  change r*(⟪T u,u⟫_ℂ).re ≤ ‖g‖^2 + r*‖T (u-g)‖*(‖u‖+‖g‖)
  rw [← map_sub] at hx
  linarith only [hz,mul_le_mul_of_nonneg_left hx hr.le,mul_le_mul_of_nonneg_left hy hr.le]

theorem Tight.upper (a : Tight w u v)
    (hg : ∀ n, matrixCube (A n) (1/8))
    (ha : ∀ n, (w n).a = matrixHeat (A n) (hg n)) (hu : ∀ n, ‖u n‖ = 1)
    (hs : ∀ n, 0 < s n) (hp : 0 < σ)
    (ht : Tendsto (fun n => s n/(w n).t) atTop (𝓝 σ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, s n * (⟪Screen.corr (w n).a (s n) (u n),u n⟫_ℂ).re ≤ ‖v‖^2 + ε := by
  have hh := ((ht.mul ((a.residual hs hp ht).norm.const_mul 2)).mul_const (1+‖v‖))
  rw [norm_zero,mul_zero,mul_zero,zero_mul] at hh
  filter_upwards [hh.eventually (ge_mem_nhds hε)] with n hn
  let g := (w n).view.adjoint v
  refine (compare_cost _ (hs n) _ g).trans (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) ((w n).lift_norm _) _) (le_trans ?_ hn))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (w n).pos,mul_left_comm 2,
    ← mul_assoc,div_mul_cancel₀ _ (w n).pos.ne',ha n,hu n]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (corr_dominated (hg n) (hs n) _) (hs n).le)
    (add_le_add le_rfl ((w n).lift_norm v)) (by positivity)
    (mul_nonneg (hs n).le (by positivity))

end Critical.Modes.Anisotropic
