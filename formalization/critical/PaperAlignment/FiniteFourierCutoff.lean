import PaperAlignment.FiniteRegular
import PaperAlignment.FiniteFourierTriangle

/-! The two-time physical integral and its single Fourier integral.
The vanished mode is excluded only on a null set in Euclidean momentum. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 630000
local notation "X" => Coordinates 4
local notation "P" => ℝ × X

variable (m : UnitTorusMollifier) {T t : ℝ} {Q : Entries}

def clipped (m : UnitTorusMollifier) (T : ℝ) (Q : Entries) :=
  laplace (loMeasure (2*T)) exponent (fun z => cap T z.1 * lo m z) Q

theorem clipped_order (hT : 1 ≤ T) :
    Order (loMeasure (2*T)) rad (lo m) 0 (fun z => cap T z.1 * lo m z) := by
  refine ⟨(((cap_measurable T).comp measurable_fst).mul (lo_measurable m)).aestronglyMeasurable,?_⟩
  filter_upwards [low_positive m (2*T)] with z hz
  obtain ⟨hl,hu⟩ := cap_range (zero_lt_one.trans_le hT) hz.1
  rw [Real.norm_of_nonneg (mul_nonneg hl hz.2),pow_zero,mul_one]
  exact mul_le_of_le_one_left hz.2 hu

theorem clipped_integrable (hT : 1 ≤ T) (hQ : Q ∈ cube) :
    Integrable (term exponent (fun z => cap T z.1 * lo m z) Q) (loMeasure (2*T)) :=
  (low_budget m (show 1 ≤ 2*T by linarith)).finite (clipped_order m hT) hQ

theorem clipped_smooth (hT : 1 ≤ T) : ContDiffOn ℝ ∞ (clipped m T) cube :=
  (low_budget m (show 1 ≤ 2*T by linarith)).smooth (clipped_order m hT)

theorem form_positive (hQ : Q ∈ cube) {p : X} (hp : p ≠ 0) :
    0 < matrixForm (Matrix.of Q) p := by
  have hex : ∃ i : Fin 4, p i ≠ 0 := by
    by_contra! hn
    exact hp (funext hn)
  obtain ⟨i,hi⟩ := hex
  have hs : 0 < squareSum p := by
    exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum
      (f:=fun j => (p j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hh := matrixForm_change (by norm_num : (0:ℝ) ≤ 1/8) (cube_small hQ) p
  rw [matrixForm_one] at hh
  linarith only [hs,abs_le.mp hh]

theorem clipped_inner (hT : 1 ≤ T) (hQ : Q ∈ cube) :
    (fun p : X => ∫ t in Ioc 0 (2*T),
        term exponent (fun z => cap T z.1 * lo m z) Q (t,p)) =ᵐ[volume]
      (fun p => density m p * ((1-Real.exp (-T*matrixForm (Matrix.of Q) p))^2 /
        (matrixForm (Matrix.of Q) p)^2)) := by
  have hne : ∀ᵐ p : X ∂volume, p ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with p hp
  have he (t : ℝ) : term exponent (fun z => cap T z.1 * lo m z) Q (t,p) =
      density m p * ((t * cap T t) * Real.exp (-t*matrixForm (Matrix.of Q) p)) := by
    rw [term_value]
    simp only [lo]
    ring
  simp_rw [he]
  rw [integral_const_mul,cap_integral (zero_lt_one.trans_le hT) (form_positive hQ hp)]

theorem clipped_eq (hT : 1 ≤ T) (hQ : Q ∈ cube) :
    clipped m T Q = ∫ p : X, density m p *
      ((1-Real.exp (-T*matrixForm (Matrix.of Q) p))^2 / (matrixForm (Matrix.of Q) p)^2) := by
  have hi := clipped_integrable m hT hQ
  unfold clipped laplace
  unfold loMeasure at hi ⊢
  exact (integral_prod_symm _ hi).trans (integral_congr_ae (clipped_inner m hT hQ))

theorem clipped_fourier_integrable (hT : 1 ≤ T) (hQ : Q ∈ cube) :
    Integrable (fun p : X => density m p *
      ((1-Real.exp (-T*matrixForm (Matrix.of Q) p))^2 / (matrixForm (Matrix.of Q) p)^2)) := by
  have hi := clipped_integrable m hT hQ
  unfold loMeasure at hi
  exact hi.integral_prod_right.congr (clipped_inner m hT hQ)

end Critical.TwoLoop.Return.FinitePart
end

