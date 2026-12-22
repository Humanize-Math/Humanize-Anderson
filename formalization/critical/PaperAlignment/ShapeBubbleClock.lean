import PaperAlignment.ShapeBubbleTrace
import PaperAlignment.ShapeBubbleEstimate
import Critical.ClockFrozenJacobi
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The derivative of the physical reciprocal clock. These statements
accept entrywise derivatives of the kinetic and scalar parameters. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}

variable {G H : KineticMatrix} {η ρ q v E F D r : ℝ}

def y (G : KineticMatrix) (q : ℝ) := Real.sqrt G.det / (d₀*q)
def speed (G H : KineticMatrix) (q v : ℝ) :=
  y G q * ((G⁻¹*H).trace/2 - v/q)

theorem y_deriv {g : ℝ → KineticMatrix} {p : ℝ → ℝ}
    (hG : matrixCube (g t) (1/32)) (hp : 0 < p t) (hd : HasDerivAt p v t)
    (h : ∀ i j, HasDerivAt (fun u => g u i j) (H i j) t) :
    HasDerivAt (fun u => y (g u) (p u)) (speed (g t) H (p t) v) t := by
  let G := fun u => g (t+u)
  let q := fun u => p (t+u)
  have he : G 0 = g t := by simp [G]
  have hf : q 0 = p t := by simp [q]
  have hu : HasDerivAt q v 0 :=
    HasDerivAt.comp_const_add t 0 (f := p) (by rwa [add_zero])
  have hg (i j) : HasDerivAt (fun u => G u i j) (H i j) 0 :=
    HasDerivAt.comp_const_add t 0 (f := fun u => g u i j) (by simpa only [add_zero] using h i j)
  have hx := Physical.Frozen.clock_deriv (by rw [he]; exact hG : matrixCube (G 0) (1/32))
    (by rw [hf]; exact hp : 0 < q 0) hu hg
  rw [he,hf] at hx
  have hz := HasDerivAt.comp_sub_const t t (f := fun u => y (G u) (q u))
    (f' := speed (g t) H (p t) v) (by rw [sub_self]; exact hx)
  simpa only [G,q,add_sub_cancel] using hz

/-- At the frozen matrix, the leading angular part cancels exactly. -/
theorem leading_speed (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ interior) (hq : 0 < q) :
    speed (tensor Q) ((-q) • angular m n ht Q) q (-q^2 * finiteSpeed m n Q t) =
      finiteSpeed m n Q t / d Q := by
  rw [speed,y,Matrix.mul_smul,Matrix.trace_smul,angular_trace m n ht hQ,smul_zero,d]
  have hd := d₀_range.1
  have hs := tensor_positive hQ
  field_simp
  ring

theorem scalar_error (hq : 0 < q) (h : |(G⁻¹*H).trace| ≤ q * E)
    (hv : |v + q^2 * r| ≤ q^2 * F)
    (hh : |Real.sqrt G.det - 1| ≤ ρ) (hs : Real.sqrt G.det ≤ 2) (hr : |r| ≤ D) :
    |speed G H q v - r/d₀| ≤ (2*(E/2 + F) + ρ*D)/d₀ := by
  have hd := d₀_range.1
  have hx : |(G⁻¹*H).trace/(2*q) - (v + q^2*r)/q^2| ≤ E/2 + F := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < 2*q),
      abs_of_pos (by positivity : 0 < q^2)]
    exact add_le_add ((div_le_iff₀ (by positivity)).mpr (h.trans_eq (by ring)))
      ((div_le_iff₀ (by positivity)).mpr (hv.trans_eq (by ring)))
  have he : speed G H q v - r/d₀ =
      (Real.sqrt G.det * ((G⁻¹*H).trace/(2*q) - (v + q^2*r)/q^2) +
      (Real.sqrt G.det - 1)*r)/d₀ := by
    unfold speed y
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hd]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hd.le
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add (mul_le_mul hs hx (abs_nonneg _) zero_le_two)
    (mul_le_mul hh hr (abs_nonneg _) ((abs_nonneg _).trans hh))

end Critical.TwoLoop.Return.FinitePart.Mixing
end
