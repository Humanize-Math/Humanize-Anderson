import Critical.ShortRandom

/-! Section 13. Separate the connected fourth moment, the two equal
covariance pairings, and the term containing a mean. We first work at
a fixed cutoff, with no uniform bound required on the unsmoothed field. -/
noncomputable section
namespace Critical.ShortTest.Random
open FixedMass PAM4D MeasureTheory Third
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] (d : Random Ω) (μ : Measure Ω)

def J := d.K*d.P + d.P*d.K'*d.P
def form (v u : UnitTorusL2) : ℝ := (⟪v,d.J u⟫_ℂ).re
def mean : UnitTorusL2 := ∫ ω, d.V ω d.ψ ∂μ
def fluct (ω : Ω) : UnitTorusL2 := d.V ω d.ψ - d.mean μ
def cov : UnitTorusL2 := ∫ ω, Third.center μ d.X ω • d.fluct μ ω ∂μ
def square (ω : Ω) : ℝ := d.form (d.fluct μ ω) (d.fluct μ ω)
def linear (ω : Ω) : ℝ := d.form (d.mean μ) (d.fluct μ ω) + d.form (d.fluct μ ω) (d.mean μ)
def mixed (F : Ω → ℝ) : ℝ := ∫ ω, Third.center μ d.X ω^2 * Third.center μ F ω ∂μ
def connected : ℝ := d.mixed μ (d.square μ) - 2*d.form (d.cov μ) (d.cov μ)

theorem split (ω : Ω) :
    d.Q ω = d.square μ ω + d.linear μ ω + d.form (d.mean μ) (d.mean μ) := by
  change d.form (d.V ω d.ψ) (d.V ω d.ψ) = _
  have he : d.V ω d.ψ = d.fluct μ ω + d.mean μ := (sub_add_cancel _ _).symm
  rw [he,square,linear]
  simp only [form,map_add,inner_add_right,inner_add_left,Complex.add_re]
  ring

theorem form_bound (x y : UnitTorusL2) : |d.form x y| ≤ ‖x‖ * (‖d.J‖ * ‖y‖) :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (d.J.le_opNorm y) (norm_nonneg _)))

theorem form_diff (x y : UnitTorusL2) :
    |d.form x x - d.form y y| ≤ ‖d.J‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have he : d.form x x - d.form y y = d.form (x-y) x + d.form y (x-y) := by
    simp only [form,map_sub,inner_sub_right,inner_sub_left,Complex.sub_re]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (d.form_bound _ _) (d.form_bound _ _)).trans_eq
    (by ring))

theorem square_meas : Measurable (d.square μ) := by
  have h : Continuous (fun v : UnitTorusL2 => d.form (v-d.mean μ) (v-d.mean μ)) :=
    Complex.continuous_re.comp ((continuous_id.sub continuous_const).inner
      (d.J.continuous.comp (continuous_id.sub continuous_const)))
  exact h.measurable.comp (d.measurableV _)

theorem linear_meas : Measurable (d.linear μ) := by
  have he : d.linear μ = fun ω => d.Q ω - d.square μ ω - d.form (d.mean μ) (d.mean μ) := by
    funext ω
    rw [d.split μ]
    ring
  rw [he]
  exact (d.measurableQ.sub (d.square_meas μ)).sub measurable_const

variable [IsProbabilityMeasure μ]

private theorem integrals {X F : Ω → ℝ} {a b : ℝ} (hx : Measurable X) (hf : Measurable F)
    (hu : ∀ ω, |X ω| ≤ a) (hv : ∀ ω, |F ω| ≤ b) :
    Integrable F μ ∧ Integrable (fun ω => Third.center μ X ω^2 * Third.center μ F ω) μ := by
  have hh (G : Ω → ℝ) {c : ℝ} (h : ∀ ω, |G ω| ≤ c) (ω) :
      |Third.center μ G ω| ≤ c + |∫ ω, G ω ∂μ| :=
    (abs_sub _ _).trans (add_le_add (h ω) le_rfl)
  refine ⟨(integrable_const b).mono' hf.aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hv ω),?_⟩
  refine (integrable_const ((a + |∫ x, X x ∂μ|)^2 * (b + |∫ x, F x ∂μ|))).mono'
    ((((hx.sub measurable_const).pow_const 2).mul
      (hf.sub measurable_const)).aestronglyMeasurable) (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hh X hu ω) 2)
    (hh F hv ω) (abs_nonneg _) (sq_nonneg _)

/-- The only terms besides the covariance product are the fourth
connected contraction and the mean times a third connected contraction. -/
theorem decompose (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖d.V ω‖ ≤ C) :
    d.mixed μ d.Q = d.connected μ + 2*d.form (d.cov μ) (d.cov μ) +
      d.mixed μ (d.linear μ) := by
  obtain ⟨C,hC,h⟩ := hb
  let L := C*‖d.ψ‖ + ‖d.mean μ‖
  have hl : 0 ≤ L := by unfold L; positivity
  have hv (ω) : ‖d.V ω d.ψ‖ ≤ C*‖d.ψ‖ :=
    ((d.V ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h ω) (norm_nonneg _))
  have hx (ω) : |d.X ω| ≤ ‖d.ψ‖ * (C*‖d.ψ‖) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hv ω) (norm_nonneg _)))
  have ht (ω) : ‖d.fluct μ ω‖ ≤ L :=
    (norm_sub_le _ _).trans (add_le_add (hv ω) le_rfl)
  have hm : ‖d.mean μ‖ ≤ L := le_add_of_nonneg_left (by positivity)
  have hf (x y : UnitTorusL2) (hu : ‖x‖ ≤ L) (hw : ‖y‖ ≤ L) :
      |d.form x y| ≤ L*(‖d.J‖*L) :=
    (d.form_bound x y).trans (mul_le_mul hu (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      (by positivity) hl)
  obtain ⟨ih,hi⟩ := integrals μ d.measurableX (d.square_meas μ) hx (fun ω =>
    hf _ _ (ht ω) (ht ω))
  obtain ⟨ik,hk⟩ := integrals μ d.measurableX (d.linear_meas μ) hx (fun ω =>
    (abs_add_le _ _).trans (add_le_add (hf _ _ hm (ht ω)) (hf _ _ (ht ω) hm)))
  have he (ω) : Third.center μ d.Q ω = Third.center μ (d.square μ) ω + Third.center μ (d.linear μ) ω := by
    simp only [Third.center,d.split μ]
    have hs : Integrable (fun x => d.square μ x + d.linear μ x) μ := ih.add ik
    rw [integral_add hs (integrable_const _),integral_add ih ik,
      integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    ring
  rw [connected,sub_add_cancel]
  unfold mixed
  simp_rw [he,mul_add]
  exact integral_add hi hk

end Critical.ShortTest.Random
