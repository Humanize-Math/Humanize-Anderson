import PaperAlignment.FiniteBudget
import PaperAlignment.FiniteFourierWindow
import Critical.ClockQuadratureBase

/-! Independent real matrix entries with the supremum norm. The trace
formula will only use the symmetric locus. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 650000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

abbrev Entries := Fin 4 → Fin 4 → ℝ
def origin : Entries := fun i j => (1:KineticMatrix) i j
def cube : Set Entries := ball origin (1/8)

def entry (i j : Fin 4) : Entries →L[ℝ] ℝ :=
  { toFun := fun Q => Q i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by fun_prop }

def exponent (z : P) : Entries →L[ℝ] ℝ :=
  -z.1 • ∑ i, ∑ j, (z.2 i*z.2 j) • entry i j

theorem exponent_apply (z : P) (Q : Entries) :
    exponent z Q = -z.1 * matrixForm (Matrix.of Q) z.2 := by
  simp only [exponent,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    smul_eq_mul,matrixForm,Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change z.2 i * z.2 j * Q i j = _
  ring

theorem exponent_cont : Continuous exponent := by
  unfold exponent
  fun_prop

theorem cube_small {Q : Entries} (h : Q ∈ cube) : matrixCube (Matrix.of Q) (1/8) := by
  change dist Q origin < 1/8 at h
  rw [dist_eq_norm] at h
  intro i j
  rw [← Real.norm_eq_abs]
  exact ((norm_le_pi_norm ((Q-origin) i) j).trans (norm_le_pi_norm (Q-origin) i)).trans h.le

theorem exponent_norm (z : P) (hz : 0 ≤ z.1) : ‖exponent z‖ ≤ 4*rad z := by
  have hp := squareSum_nonneg z.2
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold rad; positivity) ?_
  intro Q
  have he (i j : Fin 4) : |Matrix.of Q i j - (0:KineticMatrix) i j| ≤ ‖Q‖ := by
    rw [Matrix.zero_apply,sub_zero,← Real.norm_eq_abs]
    exact (norm_le_pi_norm (Q i) j).trans (norm_le_pi_norm Q i)
  have hh := matrixForm_change (norm_nonneg Q) he z.2
  rw [show matrixForm 0 z.2 = 0 by simp [matrixForm],sub_zero] at hh
  rw [exponent_apply,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hz,rad]
  exact (mul_le_mul_of_nonneg_left hh hz).trans_eq (by ring)

theorem exponent_decay (z : P) (hz : 0 ≤ z.1) (Q : Entries) (hQ : Q ∈ cube) :
    exponent z Q ≤ -rad z/2 := by
  have hh := matrixForm_change (by norm_num : (0:ℝ) ≤ 1/8) (cube_small hQ) z.2
  rw [matrixForm_one] at hh
  rw [exponent_apply,rad]
  have hl : squareSum z.2 / 2 ≤ matrixForm (Matrix.of Q) z.2 := by linarith only [abs_le.mp hh]
  linarith only [mul_le_mul_of_nonneg_left hl hz]

variable {μ : Measure P} {W : P → ℝ}

theorem kinetic_budget (hz : ∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ W z)
    (hi : Integrable (fun z => W z * Real.exp (-rad z /4)) μ) :
    Budget μ cube exponent rad W :=
  ⟨isOpen_ball,exponent_cont.aestronglyMeasurable,hi,
    hz.mono fun z h => ⟨mul_nonneg h.1 (squareSum_nonneg z.2),h.2⟩,
    hz.mono fun z h => exponent_norm z h.1,hz.mono fun z h => exponent_decay z h.1⟩

end Critical.TwoLoop.Return.FinitePart
