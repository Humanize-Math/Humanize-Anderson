import PaperAlignment.CommonStart
import PaperAlignment.CommonScalar

/-! On both measurements the scaled error in the random scalar and in its
expectation is bounded with the same constants. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


theorem Chargeable.earlier {τ : ℝ} (h : Chargeable (supply P) u τ C β M)
    (hb : β ≤ η) (hm : 0 ≤ M) : Chargeable (supply P) u τ C η M := by
  have he := mul_le_mul_of_nonneg_right hb hm
  rcases h with h | ⟨h,h'⟩
  · obtain ⟨E,he',hp,hh⟩ := h.high
    refine .inl ⟨h.bound,E,he',hp,fun z hz => ⟨(hh z hz).1,(hh z hz).2.trans ?_⟩⟩
    exact Real.exp_le_exp.mpr (by linarith only [he])
  refine .inr ⟨h,fun t ht hs hu => ?_⟩
  obtain ⟨E,he',hp,hh⟩ := h' t ht hs hu
  refine ⟨E,he',hp,fun z hz x => (hh z hz x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) (by positivity)

local notation "E₀" => torusOperatorMode 1 (0:Grid 4)

def fixedEntry (y : Contact (Space Ω) β) := modeValue y E₀ y.base⁻¹

theorem fixed_average (P : ProbabilityMeasure Ω) (y : Contact (Space Ω) β)
    (hn : Screen.Near y.a β) (hd : β ≤ 1) :
    y.physicalMean (supply P) = ∫ w, fixedEntry y w ∂supply P := by
  have hi : Integrable (fun z => (⟪E₀,y.fixedG z E₀⟫_ℂ).re) (supply P) := by
    have hm := (innerSL ℂ E₀).measurable.comp
      ((y.fixed_measurable hn hd).apply_continuousLinearMap E₀)
    refine Integrable.re (.mono' (integrable_const (‖E₀‖*(y.S/(β/2)*‖E₀‖)))
      hm.aestronglyMeasurable (.of_forall fun z => ?_))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((y.fixedG z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (y.fixed_spec hn hd z).2 (norm_nonneg _))) (norm_nonneg _))
  unfold Contact.physicalMean fixedEntry modeValue LinearFlow.Meter.diagonal LinearFlow.Meter.entry
  dsimp only
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hp := y.base_pos
  field_simp
  ring

def commonError (t C D η M : ℝ) :=
  (Real.exp t)^2 * (D*C^2 + 2*Real.exp (-(η*M)/60))

structure ScalarGap (P : ProbabilityMeasure Ω) (a b : Course (Space Ω) m)
    (i j : ℕ) (t D η M : ℝ) (y z : Contact (Space Ω) β) : Prop where
  moving :
    radiusTime t * (∫ w, |Alarm.Kernel.constant y.field w -
      Alarm.Kernel.constant z.field w| ∂supply P) ≤ commonError t (2/β) D η M
  fixed :
    radiusTime t * (∫ w, |fixedEntry y w - fixedEntry z w| ∂supply P) ≤
      commonError t (4/β) D η M
  height : |heightAt a P i t - heightAt b P j t| ≤ commonError t (2/β) D η M
  mean : |radiusTime t * y.physicalMean (supply P) - radiusTime t * z.physicalMean (supply P)| ≤
    commonError t (4/β) D η M

private theorem mean_gap {F G : Space Ω → ℝ} (hf : Integrable F (supply P))
    (hg : Integrable G (supply P)) (t : ℝ) :
    |radiusTime t * (∫ w, F w ∂supply P) - radiusTime t * (∫ w, G w ∂supply P)| ≤
      radiusTime t * (∫ w, |F w - G w| ∂supply P) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ radiusTime t from sq_nonneg _),
    ← integral_sub hf hg]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)

theorem scalar_comparison (P : ProbabilityMeasure Ω) (q : Plan β)
    (hη : β ≤ η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j D t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Common a b D →
      Face a t i → Face b t j → Paid W a n i → Paid W b n' j →
      Solution a i t y → Solution b j t z → Screen.Near y.a β → t ≤ -(η*M)/2 →
      Chargeable (supply P) y.response a.τ (2/β) β M →
      Chargeable (supply P) z.response b.τ (2/β) β M →
      Chargeable (supply P) y.fixedResponse a.τ (4/β) β M →
      Chargeable (supply P) z.fixedResponse b.τ (4/β) β M →
      ScalarGap P a b i j t D η M y z := by
  have hp := q.beta.trans_le hη
  filter_upwards [common_mode P q (4/β) hp hη',common_constant P q hp hη',
    eventually_ge_atTop (0:ℝ)] with M h₁ h₂ hm
  intro W m a b n n' i j D t y z sa sb he hi hj ha hb hy hz hn ht hu hv hu' hv'
  have ha' := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht'' := neg_injective (hy.time.trans hz.time.symm)
  have hn' : Screen.Near z.a β := ha' ▸ hn
  have ht' : y.base = z.base := by rw [Contact.base,Contact.base,Contact.S,Contact.S,ht'']
  have hmoving := mul_le_mul_of_nonneg_left
    (h₂ sa sb he hi.bound hj.bound ha hb hy hz (hi.inside.1.trans ht) (hj.inside.1.trans ht)
      (hu.earlier hη hm) (hv.earlier hη hm)) (show 0 ≤ radiusTime t from sq_nonneg _)
  have hh : (∫ w, |fixedEntry y w - fixedEntry z w| ∂supply P) ≤
      D*(4/β)^2 + 2*Real.exp (-(η*M)/60) := by
    unfold fixedEntry
    rw [ht']
    refine h₁ sa sb he hi.bound hj.bound ha hb hy hz hn (hi.inside.1.trans ht)
      (hj.inside.1.trans ht) ?_ (hv'.earlier hη hm) ?_ (hz.fixed_bound hn')
    · rw [← ht']
      exact hu'.earlier hη hm
    · rw [← ht']
      exact hy.fixed_bound hn
  have hfixed := mul_le_mul_of_nonneg_left hh (show 0 ≤ radiusTime t from sq_nonneg _)
  refine ⟨hmoving,hfixed,?_,?_⟩
  · rw [hy.scalar P,hz.scalar P]
    exact (mean_gap (hy.integrable P) (hz.integrable P) t).trans hmoving
  · rw [fixed_average P y hn q.short,fixed_average P z hn' q.short]
    exact (mean_gap (mode_integrable P y hn q.short E₀ y.base⁻¹)
      (mode_integrable P z hn' q.short E₀ z.base⁻¹) t).trans hfixed

end Critical.Shield.Reset
