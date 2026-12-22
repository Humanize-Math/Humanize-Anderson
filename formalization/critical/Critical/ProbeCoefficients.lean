import Critical.Escape
import Critical.Membership

/-!
# Real matrix of the smoothed Fourier probe

The two real coordinates of a complex coefficient occupy distinct rows,
with one common column.  The absolute sum of the operator norms permits
testing an arbitrary H⁻¹⁶ kernel.  The sum of squared values is exactly
the smoothed Hilbert--Schmidt norm used in the escape argument.
-/

noncomputable section
open PAM4D FixedMass
open scoped ENNReal FixedMass

namespace Critical.ProbeCoefficients

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Row := Grid 4 × Bool
abbrev Col := Grid 4

/-- Smoothing factor on either side of the kernel. -/
def damp (k : Grid 4) : ℝ := ((1 + frequency k) ^ (22 : ℕ))⁻¹

/-- The false row is real and the true row imaginary. -/
def part (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.imCLM else Complex.reCLM

private def coord (k : Mode) : Fourier →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun x : Fourier => x k
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : Fourier →ₗ[ℝ] ℂ) 1
    (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x k)

def multiplier (k : Mode) : ℝ :=
  energy k ^ (8 : ℕ) * damp k.1 * damp k.2

def entry (p : Row × Col) : Fourier →L[ℝ] ℝ :=
  multiplier (p.1.1,p.2) • (part p.1.2).comp (coord (p.1.1,p.2))

theorem entry_apply (p : Row × Col) (x : Fourier) :
    entry p x = energy (p.1.1,p.2) ^ (8 : ℕ) * damp p.1.1 * damp p.2 *
      part p.1.2 (x (p.1.1,p.2)) := rfl

theorem entry_kernel16 (R : UnitTorusOperator) (p : Row × Col) :
    entry p (kernel16 R) = damp p.1.1 * damp p.2 *
      part p.1.2 (torusOperatorKernelCoeff R p.1.1 p.2) := by
  have he (k : Mode) : energy k ^ (8 : ℕ) = (factor 16 k)⁻¹ := by
    have hp := zero_lt_one.trans_le (energy_ge k)
    rw [factor, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le,
      show (-16:ℝ) * (1/2) = -((8:ℕ):ℝ) by norm_num,
      Real.rpow_neg hp.le, inv_inv, Real.rpow_natCast]
  rw [entry_apply, kernel16_apply, ← Complex.real_smul, map_smul, smul_eq_mul, he]
  have hp := factor_pos 16 (p.1.1,p.2)
  field_simp
  ring

private theorem freq_nonneg (k : Grid 4) : 0 ≤ frequency k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem damp_pos (k : Grid 4) : 0 < damp k := by
  have := freq_nonneg k
  unfold damp
  positivity

theorem multiplier_pos (k : Mode) : 0 < multiplier k :=
  mul_pos (mul_pos (pow_pos (zero_lt_one.trans_le (energy_ge k)) _) (damp_pos _)) (damp_pos _)

private theorem norm_entry (p : Row × Col) : ‖entry p‖ ≤ multiplier (p.1.1,p.2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (multiplier_pos _).le
  intro x
  have hp (b : Bool) (z : ℂ) : ‖part b z‖ ≤ ‖z‖ := by
    rw [Real.norm_eq_abs]
    cases b
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  change ‖multiplier (p.1.1,p.2) * part p.1.2 (x (p.1.1,p.2))‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (multiplier_pos _).le]
  exact mul_le_mul_of_nonneg_left ((hp _ _).trans
    (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x _)) (multiplier_pos _).le

private def majorant (k : Grid 4) : ℝ := ((1 + frequency k) ^ (14 : ℕ))⁻¹

private theorem summable_majorant : Summable majorant := by
  have h := weighted_grid (show (0 : ℝ) < 12 by norm_num)
  apply h.congr
  intro k
  have hf := freq_nonneg k
  rw [show -(12:ℝ)-2 = -((14:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

theorem summable_multiplier : Summable multiplier := by
  have h (k : Grid 4) : 0 ≤ majorant k := by
    have := freq_nonneg k
    unfold majorant
    positivity
  apply (summable_majorant.mul_of_nonneg summable_majorant h h).of_nonneg_of_le
    (fun k => (multiplier_pos k).le)
  intro k
  have h₁ := freq_nonneg k.1
  have h₂ := freq_nonneg k.2
  have hle : energy k ≤ (1 + frequency k.1) * (1 + frequency k.2) := by
    unfold energy
    linarith [mul_nonneg h₁ h₂]
  calc
    _ ≤ ((1 + frequency k.1) * (1 + frequency k.2)) ^ (8 : ℕ) * damp k.1 * damp k.2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans (energy_ge k)) hle 8)
          (damp_pos _).le) (damp_pos _).le
    _ = majorant k.1 * majorant k.2 := by
      unfold majorant damp
      rw [mul_pow]
      field_simp
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]

private def layout : Mode × Bool ≃ Row × Col where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem summable_norm : Summable (fun p => ‖entry p‖) := by
  apply layout.summable_iff.mp
  have hc : Summable (fun _ : Bool => (1 : ℝ)) := (hasSum_fintype _).summable
  apply (summable_multiplier.mul_of_nonneg hc (fun k => (multiplier_pos k).le)
    (fun _ => zero_le_one)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  rw [mul_one]
  exact norm_entry _

private theorem multiplier_sq (k : Mode) :
    multiplier k ^ 2 = energy k ^ (16 : ℕ) / smoothDenominator k := by
  unfold multiplier damp smoothDenominator
  rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    div_eq_mul_inv, mul_inv, mul_assoc]

private theorem sum_parts (x : Fourier) (k : Mode) :
    (∑' b : Bool, (entry (layout (k,b)) x)^2) = smoothEntry x k := by
  rw [tsum_fintype, Fintype.sum_bool]
  change (multiplier k * (x k).im)^2 + (multiplier k * (x k).re)^2 =
    energy k ^ 16 / smoothDenominator k * ‖x k‖ ^ 2
  rw [mul_pow, mul_pow, ← mul_add, multiplier_sq, add_comm, Complex.sq_norm,
    Complex.normSq_apply, sq, sq]

theorem summable_sq (x : Fourier) : Summable (fun p => (entry p x)^2) := by
  apply layout.summable_iff.mp
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  exact (smoothEntry_summable x).congr fun k => (sum_parts x k).symm

set_option maxHeartbeats 500000 in
theorem sum_sq_eq (x : Fourier) : (∑' p, (entry p x)^2) = smoothHSsq x := by
  have hs := layout.summable_iff.mpr (summable_sq x)
  simp only [Function.comp_def] at hs
  rw [← layout.tsum_eq (fun p => (entry p x)^2), hs.tsum_prod]
  exact tsum_congr (sum_parts x)

theorem dominates (x : Fourier) : ‖to94 x‖^2 ≤ ∑' p, (entry p x)^2 :=
  (norm94_le_smoothHSsq x).trans_eq (sum_sq_eq x).symm


end Critical.ProbeCoefficients
