import PaperAlignment.WorkingStrength

/-! Working parameters in the fixed kinetic cube of the manuscript. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Trajectory.FirstContact Trajectory.Body Method.Vary
open scoped FixedMass NNReal InnerProductSpace Matrix
set_option maxHeartbeats 890000
set_option maxRecDepth 3200

namespace Working
variable {β L J c g q x₀ r : ℝ} {M D : KineticMatrix}

def raw (c q : ℝ) (M : KineticMatrix) : Trajectory.Body :=
  (c,Real.sqrt q,Trajectory.Chart.entries M)

theorem raw_matrix (h : ∀ i j, M i j = M j i) : G (raw c q M) = M := by
  let i := cut _ zero_lt_one (base_inside (N := (1:ℝ)) zero_lt_one)
  exact center_matrix (i := i) (c := c) h

theorem raw_clock (h : ∀ i j, M i j = M j i) (hq : 0 < q) :
    clock (raw c q M) = yPaper M q := by
  rw [clock_formula,raw_matrix h]
  exact congrArg (yPaper M) (Real.sq_sqrt hq.le)

structure Pair (n : ℕ) (M D : KineticMatrix) : Prop where
  physical : matrixCube M (1/128)
  reference : matrixCube D (1/128)
  symm : ∀ i j, M i j = M j i
  symmetric : ∀ i j, D i j = D j i
  near : ∀ i j, |M i j - D i j| ≤ ((n : ℝ)^4)⁻¹

variable {n : ℕ}

theorem Pair.flip (h : Pair n M D) : Pair n D M :=
  ⟨h.reference,h.physical,h.symmetric,h.symm,fun i j => by rw [abs_sub_comm]; exact h.near i j⟩

theorem Pair.control (h : Pair n M D) (hn : 4 ≤ (n:ℝ)) (hx : |offset L q D| ≤ 1/4) :
    |offset L q M - offset L q D| ≤ 24*((n : ℝ)^4)⁻¹ := by
  refine change_offset h.reference h.near ?_ hx
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hn 4
  linarith only [he]

theorem Pair.both (h : Pair n M D) (hn : 4 ≤ (n:ℝ))
    (h₀ : x₀ ≤ 1/8) (hx : |offset L q D| ≤ x₀ ∨ |offset L q M| ≤ x₀) :
    |offset L q M - offset L q D| ≤ 24*((n : ℝ)^4)⁻¹ ∧
    |offset L q M| ≤ x₀ + 24*((n : ℝ)^4)⁻¹ ∧
    |offset L q D| ≤ x₀ + 24*((n : ℝ)^4)⁻¹ := by
  have he : |offset L q M - offset L q D| ≤ 24*((n : ℝ)^4)⁻¹ := by
    rcases hx with hx | hx
    · exact h.control hn (by linarith)
    rw [abs_sub_comm]
    exact h.flip.control hn (by linarith)
  refine ⟨he,?_⟩
  have hu := abs_abs_sub_abs_le_abs_sub (offset L q M) (offset L q D)
  rcases hx with hx | hx <;> constructor <;> linarith only [hx,abs_le.mp (hu.trans he),
    abs_nonneg (offset L q M - offset L q D),he]

theorem small_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ (n:ℝ) ∧ 24*((n:ℝ)^4)⁻¹ ≤ ε := by
  have h := (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0) |>.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.const_mul 24
  rw [mul_zero] at h
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4:ℝ))).and
    (h.eventually (ge_mem_nhds he))

end Working
end Critical.Shield.Prescribed
