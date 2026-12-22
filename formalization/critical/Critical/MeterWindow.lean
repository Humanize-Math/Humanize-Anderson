import Critical.TangentStrict
import Critical.StripLocalRay

/-! A second moment estimate on moving-base secants suffices for
the directional comparison. Both positive and negative increments
are included. The truncation is on the compensated difference. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 450000
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x v : E} {f : E → Ω → ℝ} {M T : ℝ}

abbrev offsets (x : E) := 𝓝[{p : E × ℝ | p.2 ≠ 0}] (x,0)

def change (f : E → Ω → ℝ) (v : E) (p : E × ℝ) (z : Ω) :=
  (f (p.1+p.2 • v) z - f p.1 z) / p.2

structure SquareSecants (μ : Measure Ω) (f : E → Ω → ℝ) (x v : E) (M : ℝ) : Prop where
  integrable : ∀ y, Integrable (f y) μ
  bound : ∀ᶠ p in offsets x,
    Integrable (fun z => change f v p z ^ 2) μ ∧ (∫ z, change f v p z ^ 2 ∂μ) ≤ M

structure Shift (μ : Measure Ω) (f : E → Ω → ℝ) (x v : E) where
  good : Set Ω
  meas : MeasurableSet good
  d : Ω → ℝ
  regular : ∀ p : ℕ → E × ℝ, Tendsto p atTop (offsets x) →
    ∀ᵐ z ∂μ.restrict good, Tendsto (fun n => change f v (p n) z) atTop (𝓝 (d z))
  motion : Ω → ℝ
  move : Integrable motion μ
  zero : (∫ z, motion z ∂μ) = 0
  square : Integrable (fun z => motion z^2) μ
  finite : IntegrableOn (fun z => |d z + motion z|) good μ

namespace Shift
variable (h : Shift μ f x v) (hs : SquareSecants μ f x v M)

def driver (p : E × ℝ) (z : Ω) := change f v p z + h.motion z

def cost := ∫ z in h.good, |h.d z + h.motion z| ∂μ

def penalty (M T : ℝ) :=
  μ.real h.goodᶜ*T + (2*M + 2*(∫ z, h.motion z^2 ∂μ))/T

include hs in
omit [IsFiniteMeasure μ] in
theorem integrable (p : E × ℝ) : Integrable (h.driver p) μ :=
  (((hs.integrable (p.1+p.2 • v)).sub (hs.integrable p.1)).div_const p.2).add h.move

include hs in
omit [IsFiniteMeasure μ] in
theorem difference (p : E × ℝ) :
    (∫ z, h.driver p z ∂μ) =
      ((∫ z, f (p.1+p.2 • v) z ∂μ) - (∫ z, f p.1 z ∂μ))/p.2 := by
  have hi : Integrable (change f v p) μ :=
    ((hs.integrable (p.1+p.2 • v)).sub (hs.integrable p.1)).div_const p.2
  unfold driver
  rw [integral_add hi h.move,h.zero,add_zero]
  unfold change
  rw [integral_div,integral_sub (hs.integrable _) (hs.integrable _)]

theorem truncate {g : Ω → ℝ} (hi : Integrable (fun z => |g z|) μ) (ht : 0 < T) :
    Integrable (fun z => min |g z| T) μ := by
  refine (integrable_const T).mono' (hi.aemeasurable.min
    aemeasurable_const).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (le_min (abs_nonneg _) ht.le)]
  exact min_le_right _ _

include hs in
theorem limit_good (ht : 0 < T) :
    Tendsto (fun p => ∫ z in h.good, min |h.driver p z| T ∂μ) (offsets x)
      (𝓝 (∫ z in h.good, min |h.d z + h.motion z| T ∂μ)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro p hp
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => T) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun n =>
      (truncate (g := h.driver (p n)) (h.integrable hs (p n)).abs ht).integrableOn.aestronglyMeasurable
  · refine .of_forall fun p => .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) ht.le)]
    exact min_le_right _ _
  · exact (h.regular p hp).mono (fun z hz => (hz.add_const (h.motion z)).abs.min tendsto_const_nhds)

include hs in
theorem truncated (ht : 0 < T) :
    ∀ᶠ p in offsets x, |∫ z, h.driver p z ∂μ| ≤
      (∫ z in h.good, min |h.driver p z| T ∂μ) + h.penalty M T := by
  filter_upwards [hs.bound] with p hp
  have hi := (h.integrable hs p).abs
  have ha := truncate (g := h.driver p) hi ht
  have hb : (∫ z in h.goodᶜ, min |h.driver p z| T ∂μ) ≤ μ.real h.goodᶜ * T := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact integral_mono ha.integrableOn (integrable_const _) (fun z => min_le_right _ _)
  have hc : Integrable (fun z => 2 * change f v p z ^ 2 + 2 * h.motion z ^ 2) μ :=
    (hp.1.const_mul 2).add (h.square.const_mul 2)
  have hd : (∫ z, 2 * change f v p z ^ 2 + 2 * h.motion z ^ 2 ∂μ) ≤
      2*M + 2*(∫ z, h.motion z^2 ∂μ) := by
    rw [integral_add (hp.1.const_mul 2) (h.square.const_mul 2),
      integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp.2 (by norm_num)) le_rfl
  refine abs_integral_le_integral_abs.trans ((integral_mono hi (ha.add (hc.div_const T))
    (fun z => ?_)).trans ?_)
  · change |h.driver p z| ≤ min |h.driver p z| T +
      (2 * change f v p z ^ 2 + 2 * h.motion z ^ 2)/T
    rcases le_total |h.driver p z| T with he|he
    · rw [min_eq_left he]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right he,← sub_le_iff_le_add',le_div_iff₀ ht]
    have h₀ : |h.driver p z|^2 ≤ 2 * change f v p z ^ 2 + 2 * h.motion z ^ 2 := by
      rw [sq_abs,driver]
      nlinarith only [sq_nonneg (change f v p z - h.motion z)]
    nlinarith only [h₀,mul_le_mul_of_nonneg_left he (abs_nonneg (h.driver p z)),sq_nonneg T]
  · simp only [Pi.add_apply,Pi.div_apply]
    rw [integral_add ha (hc.div_const T),integral_div,← integral_add_compl h.meas ha,
      penalty,← add_assoc]
    exact add_le_add (add_le_add le_rfl hb) (div_le_div_of_nonneg_right hd ht.le)

end Shift
end Critical.Tangent
