import Critical.AnnulusDominated

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Clipping
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularVectorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}






local notation "μ" => (volume : Measure UnitTorus)


open ShortTest.ShortAt

def level (b : ℝ) (f : Gauge.Field) : Gauge.Field :=
  ⟨fun x => (clip b (f x).re:ℂ),Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.min (Complex.continuous_re.comp f.continuous)))⟩

theorem level_gap (b : ℝ) (f g : Gauge.Field) :
    ‖level b f - level b g‖ ≤ ‖f-g‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  change ‖(clip b (f x).re:ℂ) - (clip b (g x).re:ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (clip_lip _ _ _).trans ((Complex.abs_re_le_norm (f x - g x)).trans
    ((f-g).norm_coe_le_norm x))

def mask (b : ℝ) (f : Gauge.Field) : Operator :=
  cellProject {x | |(f x).re| < b}
    ((isOpen_lt (Complex.continuous_re.comp f.continuous).abs continuous_const).measurableSet)

def jet (b : ℝ) (f d : Gauge.Field) : Operator := mask b f * torusMultiplication (retain d)

theorem jet_ae (b : ℝ) (f d : Gauge.Field) (u : UnitTorusL2) :
    ∀ᵐ x ∂μ, jet b f d u x = ((if |(f x).re| < b then (d x).re else 0:ℝ):ℂ) * u x := by
  unfold jet mask
  rw [ContinuousLinearMap.mul_apply]
  filter_upwards [cellProject_ae _ _ (torusMultiplication (retain d) u),
    torusMultiplication_coe (retain d) u] with x hx h'
  rw [hx]
  by_cases h : |(f x).re| < b <;> simp [h,h',retain_apply]

theorem vector_slope {f : ℝ → Gauge.Field} {D : ℝ≥0} (hf : LipschitzWith D f)
    {t : ℝ} (u d : UnitTorusL2)
    (hd : ∀ᵐ x ∂μ, HasDerivAt (fun r => f r x * u x) (d x) t) :
    HasDerivAt (fun r => torusMultiplication (f r) u) d t := by
  let V := _root_.slope (fun r => torusMultiplication (f r) u) t
  let F := fun r x => _root_.slope (fun a => f a x * u x) t r
  have he (r) : ⇑(V r) =ᵐ[μ] F r := by
    dsimp [V]
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul ((r-t)⁻¹) (torusMultiplication (f r) u - torusMultiplication (f t) u),
      Lp.coeFn_sub (torusMultiplication (f r) u) (torusMultiplication (f t) u),
      torusMultiplication_coe (f r) u, torusMultiplication_coe (f t) u] with x hx hx' hr ht
    rw [hx,Pi.smul_apply,hx',Pi.sub_apply,hr,ht]
    simp only [F,slope_def_module]
  have hi := ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp
    (Lp.memLp u)).const_mul ((D:ℝ)^2)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine dominated he hi ?_ (hd.mono fun _ h => hasDerivAt_iff_tendsto_slope.mp h)
  filter_upwards [self_mem_nhdsWithin] with r hr
  filter_upwards with x
  have hh : 0 < ‖r-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have he' : ‖f r x - f t x‖ ≤ D * ‖r-t‖ :=
    ((f r-f t).norm_coe_le_norm x).trans (by simpa only [dist_eq_norm] using hf.dist_le_mul r t)
  dsimp only [F]
  rw [slope_def_module,← sub_mul,norm_smul,norm_inv,norm_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_mul_le_iff₀ hh,← mul_assoc,mul_comm ‖r-t‖]
  exact mul_le_mul_of_nonneg_right he' (norm_nonneg _)

theorem level_jet {f d : ℝ → Gauge.Field} {D : ℝ≥0} (b : ℝ) (hf : LipschitzWith D f)
    (hm : Continuous d) (hd : ∀ t, HasDerivAt f (d t) t) :
    ∀ᵐ t : ℝ, ∀ u, HasDerivAt (fun r => torusMultiplication (level b (f r)) u)
      (jet b (f t) (d t) u) t := by
  let F (t : ℝ) (x : UnitTorus) := (f t x).re
  let G (t : ℝ) (x : UnitTorus) := (d t x).re
  have hc : Continuous (Function.uncurry F) :=
    Complex.continuous_re.comp ((hf.continuous.comp continuous_fst).eval continuous_snd)
  have hc' : Continuous (Function.uncurry G) :=
    Complex.continuous_re.comp ((hm.comp continuous_fst).eval continuous_snd)
  have hl : LipschitzWith D (fun r => level b (f r)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm]
    exact (level_gap b (f x) (f y)).trans (by simpa only [dist_eq_norm] using hf.dist_le_mul x y)
  have hh (t x) : HasDerivAt (fun r => F r x) (G t x) t :=
    (Complex.reCLM.comp (ContinuousMap.evalCLM ℝ x)).hasFDerivAt.comp_hasDerivAt t (hd t)
  filter_upwards [regular b hc.measurable hc'.measurable hh] with t ht
  intro u
  apply vector_slope hl
  filter_upwards [ht,jet_ae b (f t) (d t) u] with x hx hx'
  rw [hx']
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (clip_derivative (hh t x) hx)).mul_const (u x)

end Critical.Shield.Method.Vary.Gauge.Clipping
