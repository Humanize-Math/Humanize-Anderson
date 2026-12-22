import Critical.MatrixProbe
import Critical.FourierPolar

/-!
Select one of four real tests at the physical endpoint. The selected
test is fixed along the entire subsequent path, so no support restriction
on intermediate laws is required in the polarization argument.
-/
noncomputable section
namespace Critical.MatrixProbe
open PAM4D FixedMass MeasureTheory Filter Topology ProbeCoefficients FourierForm
open scoped ENNReal FixedMass ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1000000

theorem bounded_left (z : Space) : Bounded (left z) := by
  refine ⟨2,by norm_num,fun k => ?_⟩
  have he : left z k =
      (Sign.sign (k,false) z.1 : ℂ) + (Sign.sign (k,true) z.1 : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [left]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Sign.abs_sign, Sign.abs_sign, Complex.norm_I]
  norm_num

theorem bounded_right (z : Space) : Bounded (right z) := by
  refine ⟨1,zero_le_one,fun k => ?_⟩
  rw [right,Complex.norm_real,Real.norm_eq_abs,Sign.abs_sign]

theorem val_eq (x : Fourier) (z : Space) : q x z = (val (left z) (right z) x).re := by
  have hs := FourierForm.summable (bounded_left z) (bounded_right z) x
  rw [paired, val, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
  apply tsum_congr
  intro k
  change multiplier k * (x k).im * Sign.sign (k.1,true) z.1 * Sign.sign k.2 z.2 +
    multiplier k * (x k).re * Sign.sign (k.1,false) z.1 * Sign.sign k.2 z.2 = _
  simp [left,right,Complex.mul_re,Complex.mul_im]
  ring

def diag (x : Fourier) (a : Grid 4 → ℂ) := (val a a x).re

theorem diag_linear {a : Grid 4 → ℂ} (ha : Bounded a) :
    ∃ f : Fourier →L[ℝ] ℝ, ∀ x, diag x a = f x := exists_clm ha ha

def tests (z : Space) := vectors (left z) (right z)

theorem tests_bounded (z : Space) (j : Fin 4) : Bounded (tests z j) :=
  vectors_bounded (bounded_left z) (bounded_right z) j

theorem tests_real (z : Space) (j : Fin 4) : flip (tests z j) = tests z j :=
  vectors_flip _ _ _

theorem select (z : Space) {μ : Law} (hm : ∀ᵐ x ∂(μ : Measure Fourier), RealSymmetric x)
    {δ : ℝ} (hd : δ ≤ probeTest μ q z) :
    ∃ j : Fin 4, δ/4 ≤ probeTest μ diag (tests z j) := by
  refine Polarization.exists_large (μ := (μ : Measure Fourier))
    (q := fun x => q x z) (d := fun j x => diag x (tests z j)) ?_ ?_ hd
  · intro j
    obtain ⟨f,hf⟩ := diag_linear (tests_bounded z j)
    simp_rw [hf]
    exact f.continuous.measurable
  · filter_upwards [hm] with x hx
    rw [val_eq]
    exact polarization (bounded_left z) (bounded_right z) hx

end Critical.MatrixProbe
