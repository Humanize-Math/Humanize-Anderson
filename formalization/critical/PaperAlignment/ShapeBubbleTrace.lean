import PaperAlignment.ShapeBubbleAngle

/-! Cost of measuring the trace-free angular velocity at G instead of Q.
Only the entries of the residual velocity are required to be small. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}

open Difference
variable {G H : KineticMatrix} {η q E : ℝ}

theorem cancel_inverse (hG : matrixCube G (1/32)) (Z : KineticMatrix) :
    G * (G⁻¹ * Z) = Z := by
  have hp : 0 < Real.sqrt G.det := by
    linarith only [abs_le.mp (det_control (by norm_num) le_rfl hG)]
  rw [← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mp hp).ne'),Matrix.one_mul]

theorem charge_trace (hG : matrixCube G (1/32)) (h : ∀ i j, |(G*H) i j| ≤ E) :
    |H.trace| ≤ 8*E := by
  have hb := relative_size (by norm_num) hG (V := H) rfl h
  have hh := trace_cost_entry (V:=H) (Z:=0) (M:=2*E)
    (by intro i j; simpa only [Matrix.zero_apply,sub_zero] using hb i j)
  rw [Matrix.trace_zero,sub_zero] at hh
  exact hh.trans_eq (by ring)

theorem angle_trace_change (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ interior)
    (hG : matrixCube G (1/32)) (hη : ∀ i j, |G i j - tensor Q i j| ≤ η) :
    |(G⁻¹ * angular m n ht Q).trace| ≤ 512*η := by
  let V := (tensor Q)⁻¹ * angular m n ht Q
  have he : tensor Q * V = angular m n ht Q := cancel_inverse (tensor_cube hQ) _
  have hb := relative_size (by norm_num) (tensor_cube hQ) he (angular_bound m n ht hQ)
  have hc : ∀ i j, |(G * (G⁻¹ * angular m n ht Q - V)) i j| ≤ 64*η := by
    intro i j
    rw [Matrix.mul_sub,cancel_inverse hG,← he,← Matrix.sub_mul,Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hm (k : Fin 4) : |(tensor Q - G) i k * V k j| ≤ η*(2*8) := by
      rw [abs_mul,Matrix.sub_apply,abs_sub_comm]
      exact mul_le_mul (hη i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (hη i k))
    refine (Finset.sum_le_sum (fun k _ => hm k)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have hh := charge_trace hG hc
  rw [Matrix.trace_sub,show V.trace = 0 from angular_trace m n ht hQ,sub_zero] at hh
  exact hh.trans_eq (by ring)

/-- The hypothesis is on the physical matrix entries H, with the full
anisotropic term kept, and never on the trace. -/
theorem trace_speed (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ interior)
    (hG : matrixCube G (1/32)) (hη : ∀ i j, |G i j - tensor Q i j| ≤ η)
    (hq : 0 < q) (hH : ∀ i j, |H i j + q * angular m n ht Q i j| ≤ q * E) :
    |(G⁻¹ * H).trace| ≤ q * (8*E + 512*η) := by
  have hh : ∀ i j, |(G * (G⁻¹ * (H + q • angular m n ht Q))) i j| ≤ q * E := by
    rw [cancel_inverse hG]
    exact hH
  have hr := charge_trace hG hh
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at hr
  have ha := angle_trace_change m n ht hQ hG hη
  have ht' : |q * (G⁻¹ * angular m n ht Q).trace| ≤ q*(512*η) := by
    rw [abs_mul,abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left ha hq.le
  exact abs_le.mpr ⟨by linarith only [abs_le.mp hr,abs_le.mp ht'],
    by linarith only [abs_le.mp hr,abs_le.mp ht']⟩

end Critical.TwoLoop.Return.FinitePart.Mixing
end
