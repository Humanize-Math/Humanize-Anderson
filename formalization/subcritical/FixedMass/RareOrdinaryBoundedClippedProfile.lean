import FixedMass.RareOriginUniformSelection
import FixedMass.PhysicalTruncation
import Mathlib.Algebra.Order.Group.MinMax

/-! The limiting bounded-zoom multiplier respects the actual physical
clipping and its profile cost. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private def rareProfileClamp (B x : ℝ) : ℝ := max (-B) (min B x)

private theorem abs_rareProfileClamp_le_abs {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    |rareProfileClamp B x| ≤ |x| := by
  refine abs_le.2 ⟨?_,?_⟩
  · exact (le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hB) (neg_abs_le x)).trans (le_max_right _ _)
  · exact max_le ((neg_nonpos.mpr hB).trans (abs_nonneg x)) ((min_le_right _ _).trans (le_abs_self x))

private theorem abs_rareProfileClamp_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    |rareProfileClamp B x| ≤ B :=
  abs_le.2 ⟨le_max_left _ _,max_le (by linarith only [hB]) (min_le_left _ _)⟩

private theorem abs_rareProfileClamp_sub_le (B D x y : ℝ) :
    |rareProfileClamp B x - rareProfileClamp D y| ≤ max |B-D| |x-y| := by
  refine (abs_max_sub_max_le_max (-B) (min B x) (-D) (min D y)).trans ?_
  rw [show -B-(-D) = -(B-D) by ring,abs_neg]
  exact max_le (le_max_left _ _) (abs_min_sub_min_le_max _ _ _ _)

set_option maxHeartbeats 2300000 in
theorem rareOriginBoundedZoom_clipped_profile
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε r C : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    {s B strength : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (hScale : Tendsto (fun n ↦ ε n/r n) atTop (𝓝 s))
    (hC : Tendsto (fun n ↦ (r n)^2*C n) atTop (𝓝 0))
    (ω : ℕ → Ω) (h : Coordinates 4 → ℝ) (hLp : MemLp h 2 volume)
    (hUniform : ∀ R (e : ℝ), 0 < e → ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : Coordinates 4) R,
      |rareOriginNoiseValue φ W strength (ε n) (r n) x (ω n)-h x| < e) :
    ∃ H : Coordinates 4 → ℝ, MemLp H 2 volume ∧ (∀ x, |H x| ≤ B/s^2) ∧
      (∫ x,(H x)^2) ≤ ∫ x,(h x)^2 ∧
      ∀ R (e : ℝ), 0 < e → ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : Coordinates 4) R,
        |(r n)^2*((clampedPotential B strength (ε n) (φ.sample W (ε n) (ω n))
          (torusProjection4 1 (r n • x))).re-C n)-H x| < e := by
  let d := B/s^2
  let D (n : ℕ) := B/(ε n/r n)^2
  let H := rareProfileClamp d ∘ h
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hHD : Measurable (rareProfileClamp d) :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hAbs (x : Coordinates 4) : |H x| ≤ |h x| := abs_rareProfileClamp_le_abs hd (h x)
  have hHLp : MemLp H 2 volume :=
    hLp.norm.mono' (hHD.comp_aemeasurable hLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hAbs x)
  refine ⟨H,hHLp,fun x ↦ abs_rareProfileClamp_le hd (h x),?_,?_⟩
  · have hh₂ := (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
    have hH₂ := (memLp_two_iff_integrable_sq hHLp.aestronglyMeasurable).1 hHLp
    apply integral_mono_ae hH₂ hh₂
    exact .of_forall fun x ↦ by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (H x)) (hAbs x) 2
  have hD : Tendsto D atTop (𝓝 d) :=
    tendsto_const_nhds.div (hScale.pow 2) (pow_ne_zero _ hs.ne')
  have hLift (n : ℕ) (x : Coordinates 4) :
      (r n)^2*(clampedPotential B strength (ε n) (φ.sample W (ε n) (ω n))
        (torusProjection4 1 (r n • x))).re =
        rareProfileClamp (D n) (rareOriginNoiseValue φ W strength (ε n) (r n) x (ω n)) := by
    change (r n)^2*max (-B/(ε n)^2) (min (B/(ε n)^2)
      (coupling strength (ε n)*(φ.sample W (ε n) (ω n) (torusProjection4 1 (r n • x))).re)) = _
    rw [mul_max_of_nonneg _ _ (sq_nonneg _),mul_min_of_nonneg _ _ (sq_nonneg _)]
    have he : (r n)^2*(B/(ε n)^2) = D n := by
      dsimp only [D]
      field_simp [(hε n).ne',(hr n).ne'] <;> ring
    rw [neg_div,mul_neg,he]
    simp only [rareProfileClamp,rareOriginNoiseValue]
    ring_nf
  intro R e he
  have hεe := half_pos he
  have hD' : ∀ᶠ n in atTop, |D n-d| < e/2 := by
    simpa only [Real.dist_eq] using hD.eventually (Metric.ball_mem_nhds d hεe)
  have hC' : ∀ᶠ n in atTop, |(r n)^2*C n| < e/2 := by
    simpa only [Real.dist_eq,sub_zero] using hC.eventually (Metric.ball_mem_nhds 0 hεe)
  filter_upwards [hD',hC',hUniform R (e/2) hεe] with n hnD hnC hnR x hx
  have hClamp := (abs_rareProfileClamp_sub_le (D n) d
    (rareOriginNoiseValue φ W strength (ε n) (r n) x (ω n)) (h x)).trans_lt (max_lt hnD (hnR x hx))
  rw [mul_sub,hLift,sub_right_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add hClamp hnC).trans_eq (by ring))

end FixedMass
