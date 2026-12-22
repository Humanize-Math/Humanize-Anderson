import PaperAlignment.ShapeSegment

/-! The finite part is a polynomial of degree at most four along
a physical segment. Interpolate before subtracting the logarithm.
This avoids differentiation under any conditionally convergent integral. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1400000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries}

namespace Mixing

def weight (t : ℝ) : Fin 5 → ℝ :=
  ![(4*t-1)*(4*t-2)*(4*t-3)*(4*t-4)/24,
    -(4*t)*(4*t-2)*(4*t-3)*(4*t-4)/6,
    (4*t)*(4*t-1)*(4*t-3)*(4*t-4)/4,
    -(4*t)*(4*t-1)*(4*t-2)*(4*t-4)/6,
    (4*t)*(4*t-1)*(4*t-2)*(4*t-3)/24]

def node (i : Fin 5) : ℝ := (i.val:ℝ)/4

theorem node_range (i : Fin 5) : node i ∈ Icc (0:ℝ) 1 := by
  have h : (i.val:ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
  exact ⟨by unfold node; positivity, (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    (by simpa using h)⟩

def sample (i : Fin 5) := segment m n (node i) (node_range i)

theorem weight_smooth (i : Fin 5) : ContDiff ℝ ∞ (fun t => weight t i) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => 4*t) := contDiff_const.mul contDiff_id
  have he (n : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => 4*t-n) := h.sub contDiff_const
  fin_cases i <;> simp [weight]
  · exact ((((he 1).mul (he 2)).mul (he 3)).mul (he 4)).div_const 24
  · exact ((((h.mul (he 2)).mul (he 3)).mul (he 4)).neg).div_const 6
  · exact (((h.mul (he 1)).mul (he 3)).mul (he 4)).div_const 4
  · exact ((((h.mul (he 1)).mul (he 2)).mul (he 4)).neg).div_const 6
  · exact (((h.mul (he 1)).mul (he 2)).mul (he 3)).div_const 24

theorem weight_sum (t : ℝ) : ∑ i, weight t i = 1 := by
  simp [Fin.sum_univ_succ,weight]
  ring

set_option maxHeartbeats 3200000 in
theorem weights (x y t : ℝ) :
    ∑ i, weight t i * quartic x y (node i) = quartic x y t := by
  norm_num [Fin.sum_univ_succ,weight,node,quartic]
  ring

theorem at_density (ht : t ∈ Icc (0:ℝ) 1) (p : X) :
    density (segment m n t ht) p = ∑ i, weight t i * density (sample m n i) p := by
  unfold sample
  simp_rw [segment_density]
  exact (weights _ _ _).symm

theorem at_cutoff (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ cube) {T : ℝ} (hT : 1 ≤ T) :
    clipped (segment m n t ht) T Q = ∑ i, weight t i * clipped (sample m n i) T Q := by
  simp_rw [clipped_eq _ hT hQ,at_density m n ht,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
  · exact fun i _ => (clipped_fourier_integrable (sample m n i) hT hQ).const_mul _

theorem at_constant (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ interior) :
    constantTerm (segment m n t ht) Q =
      ∑ i, weight t i * constantTerm (sample m n i) Q := by
  refine tendsto_nhds_unique (limit _ hQ) ?_
  have h := tendsto_finset_sum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    (limit (sample m n i) hQ).const_mul (weight t i)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  rw [at_cutoff m n ht (interior_cube hQ) hT]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,weight_sum,one_mul]

def extend (t : ℝ) (Q : Entries) := ∑ i, weight t i * C (sample m n i) Q

theorem agreement (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ interior) :
    C (segment m n t ht) Q = extend m n t Q := by
  unfold extend C B
  rw [at_constant m n ht hQ]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,weight_sum,one_mul]
  simp_rw [mul_div_assoc',mul_left_comm (weight t _) factor]
  rw [← Finset.sum_div,← Finset.mul_sum]

theorem smooth (Q : Entries) : ContDiff ℝ ∞ (fun t => extend m n t Q) :=
  ContDiff.sum fun i _ => (weight_smooth i).mul contDiff_const

end Mixing
end Critical.TwoLoop.Return.FinitePart
