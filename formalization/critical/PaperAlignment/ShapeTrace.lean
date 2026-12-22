import PaperAlignment.ShapeAngular

/-! Exact cancellation of the trace in the shape direction. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1400000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries}

open scoped Matrix

def moment (Q : Entries) (f : X → ℝ) : KineticMatrix :=
  Matrix.of fun i j => ∫ x, ratioEntry Q i j x * f x

theorem contraction (Q : Entries) (i : Fin 4) (x : X) (j : Fin 4) :
    (tensor Q)⁻¹ i j * ratioEntry Q j i x =
      ((tensor Q)⁻¹ i j * x i * x j) / matrixForm (tensor Q)⁻¹ x := by
  unfold ratioEntry
  ring

theorem moment_trace (hQ : Q ∈ interior) {f : X → ℝ} (hf : Integrable f) :
    ((tensor Q)⁻¹ * moment Q f).trace = ∫ x, f x := by
  let A := (tensor Q)⁻¹
  let g := fun i j x => A i j * (ratioEntry Q j i x * f x)
  have hg (i j) : Integrable (g i j) := (ratio_int hf hQ j i).const_mul _
  have hs (i) : Integrable (fun x => ∑ j, g i j x) :=
    integrable_finset_sum _ (fun j _ => hg i j)
  calc
    _ = ∑ i, ∑ j, ∫ x, g i j x := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,moment,Matrix.of_apply,g,A,
        integral_const_mul]
    _ = ∫ x, ∑ i, ∑ j, g i j x := by
      rw [integral_finset_sum _ (fun i _ => hs i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun j _ => hg i j)]
    _ = _ := by
      apply integral_congr_ae
      have hn : ∀ᵐ x : X ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with x hx
      have hp := Real.sqrt_pos.mp (dual_pos hQ hx)
      have he (i j) : g i j x = (((tensor Q)⁻¹ i j * x i * x j) /
          matrixForm (tensor Q)⁻¹ x) * f x := by
        unfold g A
        rw [← mul_assoc,contraction Q]
      simp_rw [he,← Finset.sum_mul,← Finset.sum_div]
      change matrixForm _ x / matrixForm _ x * f x = f x
      rw [div_self hp.ne',one_mul]

def angular (m n : UnitTorusMollifier) (ht : t ∈ Icc (0:ℝ) 1) (Q : Entries) :=
  (8*Real.pi^2 * Real.sqrt (tensor Q).det)⁻¹ • moment Q (direction m n t ht)

theorem angular_trace (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ interior) :
    ((tensor Q)⁻¹ * angular m n ht Q).trace = 0 := by
  obtain ⟨hi,hz⟩ := direction_zero m n ht
  rw [angular,Matrix.mul_smul,Matrix.trace_smul,moment_trace hQ hi,hz,smul_zero]

end Critical.TwoLoop.Return.FinitePart
