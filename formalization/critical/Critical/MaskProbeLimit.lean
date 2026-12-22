import Critical.MaskProbeHeat
import Critical.MaskProbeShift

/-! The Euclidean normalization of a smoothed pulse. The torus profile keeps
the fixed Euclidean normalization at all scales. The normalization error
vanishes uniformly over its center. -/

noncomputable section
namespace Critical.Shield.Pulse
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

private def pair {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E → F) (z : E × E) := ⟪f z.1, f z.2⟫_ℝ

private theorem pair_continuous {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (h : Continuous f) : Continuous (pair f) :=
  (h.comp continuous_fst).inner (h.comp continuous_snd)

private theorem pair_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {B : ℝ} (h : ∀ x, ‖f x‖ = B) (z : E × E) : ‖pair f z‖ ≤ B ^ 2 := by
  apply (norm_inner_le_norm (𝕜 := ℝ) (f z.1) (f z.2)).trans_eq
  rw [h,h,pow_two]

private theorem pair_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : E → F} (hc : Continuous f) {B : ℝ} (h : ∀ x, ‖f x‖ = B) :
    (∫ z, pair f z ∂heatLaw.prod heatLaw) = ‖∫ x, f x ∂heatLaw‖^2 := by
  have hi := integrable_of_constant_norm hc h
  have hp : Integrable (pair f) (heatLaw.prod heatLaw) :=
    (integrable_const (B^2)).mono' (pair_continuous hc).aestronglyMeasurable
      (.of_forall (pair_bound h))
  rw [integral_prod _ hp,← real_inner_self_eq_norm_sq,← integral_inner hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm,← integral_inner hi]
  rfl

variable (v : Pulse)

theorem plane_norm (x : E) : ‖v.plane x‖ = ‖v.plane 0‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [v.plane_norm_sq,v.plane_norm_sq]

/-- The Euclidean heat convolution at time t in displacement coordinates.
The heat increment at time t is √t times that at time one. -/
def euclidean (t : ℝ) : H := ∫ x, v.plane (Real.sqrt t • x) ∂heatLaw

def packet (w : ℝ) (x : E) : UnitTorusL2 :=
  if hw : 0 < w then v.moved hw x else 0

def torus (w t : ℝ) : UnitTorusL2 := ∫ x, v.packet w (Real.sqrt t • x) ∂heatLaw

private theorem heat_time {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s = t) :
    torusFourierHeat (L := 1) s hs = torusFourierHeat t ht := by
  subst t
  rfl

theorem torus_eq {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) :
    v.torus w t = torusFourierHeat (t*w^2) (mul_nonneg ht (sq_nonneg _)) (v.periodized hw) := by
  have he := heat_average (w*Real.sqrt t) (v.periodized hw)
  have hc : (w*Real.sqrt t)^2 = t*w^2 := by rw [mul_pow,Real.sq_sqrt ht,mul_comm]
  unfold torus
  simp only [packet,dif_pos hw,moved,smul_smul]
  rw [he,heat_time _ (mul_nonneg ht (sq_nonneg w)) hc]

theorem torus_raw (w : ℝ) : v.torus w v.γ = v.raw w := by
  by_cases hw : 0 < w
  · rw [v.torus_eq hw v.time.le,raw,dif_pos hw]
  · simp [torus,packet,hw,raw]

private theorem packet_continuous {w : ℝ} (hw : 0 < w) (s : ℝ) :
    Continuous (fun x : E => v.packet w (s • x)) := by
  simp only [packet,dif_pos hw]
  exact (v.moved_continuous hw).comp (continuous_const.smul continuous_id)

private theorem packet_norm {w : ℝ} (hw : 0 < w) (hs : w*v.δ < 1/2) (x : E) :
    ‖v.packet w x‖ = ‖v.plane 0‖ := by
  rw [packet,dif_pos hw,v.moved_norm hw hs]

private theorem packet_pair {w : ℝ} (hw : 0 < w) (h : w*v.δ < 1/2) (x y : E)
    (hxy : w * (dist x y + v.δ) < 1/2) :
    ⟪v.packet w x, v.packet w y⟫_ℝ = ⟪v.plane x, v.plane y⟫_ℝ := by
  have he := congrArg (fun r : ℝ => r^2) (v.moved_dist hw x y hxy)
  dsimp only at he
  rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,
    v.moved_norm hw h,v.moved_norm hw h,v.plane_norm x,v.plane_norm y] at he
  simp only [packet,dif_pos hw]
  linarith

theorem norm_sq_limit (t : ℝ) :
    Tendsto (fun w : ℝ => ‖v.torus w t‖^2) (𝓝[>] 0) (𝓝 (‖v.euclidean t‖^2)) := by
  let f (w : ℝ) (x : E) := v.packet w (Real.sqrt t • x)
  let g (x : E) := v.plane (Real.sqrt t • x)
  have hp : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w := self_mem_nhdsWithin
  have hg : Continuous g := v.plane_continuous.comp (continuous_const.smul continuous_id)
  have he : Tendsto (fun w : ℝ => ∫ z, pair (f w) z ∂heatLaw.prod heatLaw)
      (𝓝[>] 0) (𝓝 (∫ z, pair g z ∂heatLaw.prod heatLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖v.plane 0‖^2)
      (hp.mono fun w hw => (pair_continuous (v.packet_continuous hw _)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [hp,scale_small v.δ] with w hw hs
      exact .of_forall (pair_bound (f := f w) fun x => v.packet_norm hw hs _)
    · apply Eventually.of_forall
      intro z
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp,scale_small v.δ,
        scale_small (dist (Real.sqrt t • z.1) (Real.sqrt t • z.2) + v.δ)] with w hw hs hxy
      exact (v.packet_pair hw hs _ _ hxy).symm
  rw [pair_norm hg (B := ‖v.plane 0‖) (fun x => v.plane_norm _)] at he
  apply he.congr'
  filter_upwards [hp,scale_small v.δ] with w hw hs
  exact pair_norm (v.packet_continuous hw _) (B := ‖v.plane 0‖) (fun x => v.packet_norm hw hs _)

theorem norm_limit (t : ℝ) :
    Tendsto (fun w : ℝ => ‖v.torus w t‖) (𝓝[>] 0) (𝓝 ‖v.euclidean t‖) := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using (v.norm_sq_limit t).sqrt

theorem euclidean_zero :
    Tendsto v.euclidean (𝓝 0) (𝓝 (v.plane 0)) := by
  have he : Tendsto (fun t : ℝ => ∫ x, v.plane (Real.sqrt t • x) ∂heatLaw) (𝓝 0)
      (𝓝 (∫ _ : E, v.plane 0 ∂heatLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖v.plane 0‖)
      (.of_forall fun t => (v.plane_continuous.comp
        (continuous_const.smul continuous_id)).aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun x => (v.plane_norm _).le) (integrable_const _) ?_
    apply Eventually.of_forall
    intro x
    have hc : Continuous (fun t => v.plane (Real.sqrt t • x)) :=
      v.plane_continuous.comp (Real.continuous_sqrt.smul continuous_const)
    simpa only [Real.sqrt_zero,zero_smul] using hc.tendsto 0
  simpa [Measure.real] using he

theorem euclidean_double {t : ℝ} (ht : 0 ≤ t) :
    ‖v.euclidean t‖^2 ≤ ‖v.plane 0‖ * ‖v.euclidean (t+t)‖ := by
  have hp : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w := self_mem_nhdsWithin
  refine le_of_tendsto_of_tendsto (v.norm_sq_limit t)
    ((v.norm_limit (t+t)).const_mul _) ?_
  filter_upwards [hp,scale_small v.δ] with w hw hs
  have hn : ‖v.periodized hw‖ = ‖v.plane 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [v.periodized_norm_sq hw hs,v.plane_norm_sq]
  rw [v.torus_eq hw ht,v.torus_eq hw (add_nonneg ht ht),← hn]
  have hu := mul_nonneg ht (sq_nonneg w)
  rw [heat_time _ (add_nonneg hu hu) (add_mul t t (w^2))]
  exact heat_double hu (v.periodized hw)

/-- Injectivity follows by halving time and using strong continuity at zero. -/
theorem euclidean_pos {t : ℝ} (ht : 0 ≤ t) : 0 < ‖v.euclidean t‖ := by
  by_contra! h
  have hz (n : ℕ) : ‖v.euclidean (t*(1/2:ℝ)^n)‖ = 0 := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using le_antisymm h (norm_nonneg _)
    | succ n ih =>
      have hi := v.euclidean_double (by positivity : 0 ≤ t*(1/2:ℝ)^(n+1))
      rw [show t*(1/2:ℝ)^(n+1) + t*(1/2:ℝ)^(n+1) = t*(1/2:ℝ)^n by rw [pow_succ]; ring,
        ih,mul_zero] at hi
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  have hs : Tendsto (fun n : ℕ => t*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).const_mul t
  have he := v.euclidean_zero.norm.comp hs
  simp only [Function.comp_def,hz] at he
  have he' : ‖v.plane 0‖ = 0 := tendsto_nhds_unique he tendsto_const_nhds
  have hi := v.plane_norm_sq 0
  rw [he',zero_pow (by decide : 2 ≠ 0)] at hi
  exact v.mass_pos.ne hi

/-- Euclidean-normalized torus test, with normalization independent of w. -/
def fixed (w : ℝ) (y : UnitTorus) : UnitTorusL2 :=
  torusTranslationIsometry y (((‖v.euclidean v.γ‖⁻¹ : ℝ) : ℂ) • v.raw w)

theorem fixed_measurable (w : ℝ) : Measurable (v.fixed w) :=
  (continuous_unitTorusTranslation _).measurable

theorem fixed_norm (w : ℝ) (y : UnitTorus) :
    ‖v.fixed w y‖ = ‖v.euclidean v.γ‖⁻¹ * ‖v.raw w‖ := by
  rw [fixed,LinearIsometryEquiv.norm_map,norm_smul,Complex.norm_real,Real.norm_of_nonneg
    (by positivity)]

theorem fixed_limit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ y, |‖v.fixed w y‖-1| < ε := by
  have hh := (v.norm_limit v.γ).const_mul ‖v.euclidean v.γ‖⁻¹
  simp only [torus_raw,inv_mul_cancel₀ (v.euclidean_pos v.time.le).ne'] at hh
  filter_upwards [Metric.tendsto_nhds.mp hh ε hε] with w hw y
  rw [v.fixed_norm,← Real.dist_eq]
  exact hw

end Critical.Shield.Pulse
