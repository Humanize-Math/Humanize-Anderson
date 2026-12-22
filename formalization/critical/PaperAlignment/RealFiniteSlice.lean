import PaperAlignment.RealFiniteKernel

/-! Transform the low and complementary traces without a signed exchange. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

def localHeat (a t : ℝ) := Real.exp (-(a/t)) / t

def hot (Q : Entries) (t : ℝ) (x : X) :=
  (blend m).φ x * localHeat (dualRadius Q x ^ 2 / 4) t

def cold (Q : Entries) (t : ℝ) (x : X) := (blend m).φ x * t⁻¹ - hot m Q t x

theorem hot_bounds (Q : Entries) (ht : 0 < t) (x : X) :
    0 ≤ hot m Q t x ∧ hot m Q t x ≤ (blend m).φ x * t⁻¹ := by
  have hn := (blend m).nonneg x
  unfold hot localHeat
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ hn⟩
  rw [← one_div t]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) ht.le

theorem hot_int (Q : Entries) (ht : 0 < t) : Integrable (hot m Q t) := by
  have hm := (blend m).smooth.continuous.measurable
  have hd := (dual_cont Q).measurable
  refine ((density_int (blend m)).mul_const t⁻¹).mono'
    (Measurable.aestronglyMeasurable (by unfold hot localHeat; fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (hot_bounds m Q ht x).1]
  exact (hot_bounds m Q ht x).2

theorem hot_trace (hQ : Q ∈ interior) (ht : 0 < t) :
    traceAt (lo m) Q t = lead Q * ∫ x, hot m Q t x := by
  apply Complex.ofReal_injective
  let F (p x : X) := (Real.exp (-t*matrixForm (Matrix.of Q) p) : ℂ) * twisted (blend m) p x
  calc
    _ = (t:ℂ) * ∫ p : X, ∫ x : X, F p x := by
      rw [traceAt,← integral_complex_ofReal,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      unfold F
      rw [term_value,lo,integral_const_mul]
      change ((t*density m p * Real.exp _ : ℝ) : ℂ) =
        (t:ℂ)*(_*transform (blend m) p)
      rw [density_formula]
      push_cast
      ring
    _ = (t:ℂ) * ∫ x : X, ∫ p : X, F p x :=
      congrArg (fun z : ℂ => (t:ℂ)*z) (integral_integral_swap (elliptic_joint (blend m) hQ ht))
    _ = _ := by
      rw [← integral_const_mul,← integral_const_mul,← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with x
      have hF (p : X) : F p x = ((blend m).φ x : ℂ) *
          ((Real.exp (-t*matrixForm (Matrix.of Q) p) : ℂ) * spatialCharacter p x) := by
        unfold F twisted
        ring
      simp_rw [hF]
      rw [integral_const_mul,elliptic_character hQ ht x,← Complex.ofReal_mul,← Complex.ofReal_mul]
      congr 1
      unfold hot localHeat
      rw [show -(dualRadius Q x ^ 2 / 4 / t) = -(dualRadius Q x)^2/(4*t) by ring]
      field_simp
      ring

theorem cold_trace (hQ : Q ∈ interior) (ht : 0 < t) :
    traceAt (hi m) Q t = lead Q * ∫ x, cold m Q t x := by
  have he := trace_pair m hQ ht
  rw [hot_trace m hQ ht] at he
  unfold cold
  rw [integral_sub ((density_int (blend m)).mul_const _) (hot_int m Q ht),
    integral_mul_const,(blend m).mass]
  linarith

end Critical.TwoLoop.Return.FinitePart
end
