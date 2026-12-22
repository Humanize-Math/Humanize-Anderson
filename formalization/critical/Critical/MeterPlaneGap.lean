import Critical.MeterPlane
import Critical.MeterAbsolute

/-! A common-mode variational comparison with arbitrary prior masks.
Only the insertion energy of the second schedule needs an upper bound. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance meterPlaneGapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


open TwoLoop.Physical

theorem plane_integrable (P : ProbabilityMeasure Ω) (y : Contact (Space Ω) β)
    (k : Grid 4) :
    Integrable (fun w => obs k (y.field w)) (supply P) := by
  let e := torusOperatorMode 1 k
  have hm : Measurable (fun z => (⟪e,y.G z e⟫_ℂ).re) :=
    Complex.continuous_re.measurable.comp ((innerSL ℂ e).measurable.comp
      (y.measurable.apply_continuousLinearMap e))
  have hi : Integrable (fun z => (⟪e,y.G z e⟫_ℂ).re) (supply P) := by
    refine (integrable_const (‖e‖*(y.S/β*‖e‖))).mono' hm.aestronglyMeasurable (.of_forall ?_)
    intro z
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (((y.G z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (y.solve z).choose_spec.2 (norm_nonneg _))) (norm_nonneg _)))
  refine ((hi.sub' (integrable_const (y.planeBase k))).div_const (y.planeBase k ^ 2)).congr ?_
  filter_upwards with z
  exact (div_eq_iff (sq_pos_of_pos (y.plane_pos k)).ne').mpr
    ((y.plane_identity k z).trans (mul_comm _ _))

theorem plane_price (P : ProbabilityMeasure Ω) (q : Plan β) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β} {k : Grid 4},
      Schedule W a n M → Schedule W b n' M → Same a b → j ≤ b.r.k →
      Solution a i t y → Solution b j t z → Paid W b n' j →
      y.S*y.a.ω k ≤ 1 →
      Chargeable (supply P) (y.plane k) a.τ (1/β) β M →
      (∫ w, obs k (courseField a i t w) ∂supply P) -
        (∫ w, obs k (courseField b j t w) ∂supply P) ≤ 4*Real.exp (-(β*M)/60) := by
  filter_upwards [aggregate P q (1/β)] with M h
  intro W m a b n n' i j t y z k sa sb he hj hy hz hb hk hu
  obtain ⟨F,hF,hg,hp⟩ := h sb hj hb he.time hu
  have ha := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have hf (w) : obs k (y.field w) - obs k (z.field w) ≤ 4*F w := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (y.plane_pos k))
    refine (y.plane_upper z k ha ht w).trans ?_
    have h₁ : 0 ≤ F w := (sub_nonneg.mpr (sb.increasing (y.plane k) j w)).trans (hg w)
    have h₂ := pow_le_pow_left₀ y.positive.le (y.plane_lower k hk) 2
    rw [hy.phase,hz.phase]
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (hg w)) (sq_nonneg _)) ?_
    · refine sub_le_sub_left ?_ _
      rw [Energy,← he.start]
      exact sa.increasing (y.plane k) i w
    exact (mul_le_mul_of_nonneg_right h₂ h₁).trans_eq (by ring)
  rw [hy.field_eq,hz.field_eq,← integral_sub (plane_integrable P y k) (plane_integrable P z k)]
  refine (integral_mono ((plane_integrable P y k).sub' (plane_integrable P z k))
    (hF.const_mul 4) hf).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

end Critical.Shield.Reset
