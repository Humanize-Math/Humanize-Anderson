import Critical.OriginDifferentiate

/-! A bilinear observable can be differentiated in expectation along a
path whose secants have uniformly bounded second moments. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 380000
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℕ → Ω → E} {V D : Ω → E} {t : ℕ → ℝ} {a C : ℝ}

def quotient (t : ℕ → ℝ) (U : ℕ → Ω → E) (V : Ω → E) (n : ℕ) (z : Ω) :=
  (t n)⁻¹ • (U n z-V z)

structure Secants (μ : Measure Ω) (t : ℕ → ℝ) (U : ℕ → Ω → E) (V D : Ω → E) (C : ℝ) : Prop where
  ne : ∀ n, t n ≠ 0
  small : Tendsto t atTop (𝓝 0)
  speed : ∀ᵐ z ∂μ, Tendsto (fun n => quotient t U V n z) atTop (𝓝 (D z))
  integrable : ∀ n, Integrable (fun z => ‖quotient t U V n z‖^2) μ
  bound : ∀ n, (∫ z, ‖quotient t U V n z‖^2 ∂μ) ≤ C

theorem Secants.linear (h : Secants μ t U V D C) (B : E →L[ℝ] ℝ)
    (hi : ∀ n, Integrable (fun z => B (U n z)) μ)
    (hj : Integrable (fun z => B (V z)) μ)
    (ha : Tendsto (fun n => ((∫ z, B (U n z) ∂μ)-(∫ z, B (V z) ∂μ))/t n)
      atTop (𝓝 a)) [IsFiniteMeasure μ] :
    Integrable (fun z => B (D z)) μ ∧ (∫ z, B (D z) ∂μ) = a := by
  let f n z := B (quotient t U V n z)
  have he (n) : f n = fun z => (B (U n z)-B (V z))/t n := by
    funext z
    rw [show f n z = B ((t n)⁻¹ • (U n z-V z)) from rfl,map_smul,map_sub,smul_eq_mul,div_eq_inv_mul]
  have h₁ (n) : Integrable (f n) μ := by
    rw [he]
    exact ((hi n).sub hj).div_const _
  refine exchange (u := fun n z => ‖quotient t U V n z‖) (v := fun z => ‖D z‖) h₁
    (h.speed.mono fun z hz => (B.continuous.tendsto _).comp hz) ?_ h.integrable
    (h.speed.mono fun _ hz => hz.norm) h.bound ?_
  · refine ha.congr (fun n => ?_)
    rw [he,integral_div,integral_sub (hi n) hj]
  intro s hs
  refine ⟨fun _ => ‖B‖^2/s,integrable_const _,.of_forall fun n z => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (B.le_opNorm _).trans ?_
  rw [← sub_le_iff_le_add,le_div_iff₀ hs]
  linarith only [sq_nonneg (‖B‖ - s*‖quotient t U V n z‖),sq_nonneg ‖B‖,
    sq_nonneg (s*‖quotient t U V n z‖)]

theorem Secants.quadratic (h : Secants μ t U V D C) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : ∀ n, Integrable (fun z => B (U n z) (U n z)) μ)
    (hj : Integrable (fun z => B (V z) (V z)) μ)
    (hv : Integrable (fun z => ‖V z‖^2) μ)
    (ha : Tendsto (fun n => ((∫ z, B (U n z) (U n z) ∂μ)-
      (∫ z, B (V z) (V z) ∂μ))/t n) atTop (𝓝 a)) :
    let F z := B (D z) (V z) + B (V z) (D z)
    Integrable F μ ∧ (∫ z, F z ∂μ) = a := by
  intro F
  let q := quotient t U V
  let f n z := B (q n z) (V z) + B (V z) (q n z) + t n * B (q n z) (q n z)
  have he (n) : f n = fun z => (B (U n z) (U n z)-B (V z) (V z))/t n := by
    funext z
    simp only [f,q,quotient,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
      map_sub,ContinuousLinearMap.sub_apply]
    field_simp [h.ne n]
    ring
  have h₁ (n) : Integrable (f n) μ := by
    rw [he]
    exact ((hi n).sub hj).div_const _
  refine exchange (u := fun n z => ‖q n z‖) (v := fun z => ‖D z‖) h₁ ?_ ?_ h.integrable
    (h.speed.mono fun _ hz => hz.norm) h.bound ?_
  · filter_upwards [h.speed] with z hz
    have hc : Continuous (fun p : E × ℝ => B p.1 (V z) + B (V z) p.1 + p.2 * B p.1 p.1) :=
      by fun_prop
    have hx := (hc.tendsto _).comp (hz.prodMk_nhds h.small)
    simpa only [zero_mul,add_zero,Function.comp_def] using hx
  · refine ha.congr (fun n => ?_)
    rw [he,integral_div,integral_sub (hi n) hj]
  intro s hs
  refine ⟨fun z => (2*‖B‖^2/s)*‖V z‖^2,hv.const_mul _,?_⟩
  have ht : Tendsto (fun n => |t n| * ‖B‖) atTop (𝓝 0) := by
    simpa using h.small.abs.mul_const ‖B‖
  filter_upwards [ht.eventually (ge_mem_nhds (half_pos hs))] with n hn
  intro z
  have hb (x y : E) : |B x y| ≤ ‖B‖*‖x‖*‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((B x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
  unfold f
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hb _ _) (hb _ _)))
    (show |t n * B (q n z) (q n z)| ≤ |t n| * (‖B‖*‖q n z‖*‖q n z‖) by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)) |>.trans ?_)
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hs]
  linarith only [sq_nonneg (2*‖B‖*‖V z‖-s*‖q n z‖),
    mul_le_mul_of_nonneg_right hn (show 0 ≤ s*‖q n z‖^2 by positivity)]

end Critical.Tangent.Origin
