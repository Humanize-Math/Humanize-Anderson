import Critical.TransitArcEarlyCharge
import Critical.TransitArcModeTrial
import Critical.ResetPhysical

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

variable {u : Space Ω → UnitTorusL2}


open Trajectory.FirstContact LinearFlow
variable {b : Course (Space Ω) m} {n' t η : ℝ} {y z : Contact (Space Ω) β}
local notation "H" => UnitTorusL2

def modeResponse (y : Contact (Space Ω) β) (f : H) (p : ℝ) (w : Space Ω) :=
  Meter.marked f p (y.fixedG w)

def modeValue (y : Contact (Space Ω) β) (f : H) (p : ℝ) (w : Space Ω) :=
  Meter.diagonal f p (y.fixedG w)

theorem mode_integrable (P : ProbabilityMeasure Ω) (y : Contact (Space Ω) β)
    (ha : Screen.Near y.a β) (hd : β ≤ 1) (f : H) (p : ℝ) :
    Integrable (modeValue y f p) (supply P) := by
  have hm := (innerSL ℂ f).measurable.comp
    ((y.fixed_measurable ha hd).apply_continuousLinearMap f)
  have he : Integrable (fun z => (⟪f,y.fixedG z f⟫_ℂ).re) (supply P) := by
    refine Integrable.re (.mono' (integrable_const (‖f‖*(y.S/(β/2)*‖f‖)))
      hm.aestronglyMeasurable (.of_forall fun z => ?_))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((y.fixedG z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (y.fixed_spec ha hd z).2 (norm_nonneg _))) (norm_nonneg _))
  exact (he.const_mul (p^2)).sub' (integrable_const p)

theorem mode_dominant (P : ProbabilityMeasure Ω) (q : Plan β) (C : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β} {f : H} {p : ℝ},
      Schedule W a n M → Schedule W b n' M → Same a b → j ≤ b.r.k →
      Solution a i t y → Solution b j t z → Screen.Near y.a β → Paid W b n' j →
      b.r.logPoint j ≤ -(η*M)/2 →
      Chargeable (supply P) (modeResponse y f p) a.τ C η M →
      ∃ F : Space Ω → ℝ, Integrable F (supply P) ∧ (∀ w, 0 ≤ F w) ∧
        (∀ w, modeValue y f p w - modeValue z f p w ≤ F w) ∧
        (∫ w, F w ∂supply P) ≤ Real.exp (-(η*M)/60) := by
  filter_upwards [aggregate_before P q C hη hη'] with M h
  intro W m a b n n' i j t y z f p sa sb he hj hy hz hn hb ht' hu
  obtain ⟨F,hF,hg,hp⟩ := h sb hj hb ht' he.time hu
  have ha := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  refine ⟨F,hF,fun w => (sub_nonneg.mpr (sb.increasing _ j w)).trans (hg w),?_,hp⟩
  intro w
  refine (y.fixed_diagonal_upper z hn q.short ha ht f p w).trans (le_trans ?_ (hg w))
  rw [hy.phase,hz.phase]
  refine sub_le_sub_left ?_ _
  rw [Energy,← he.start]
  exact sa.increasing (modeResponse y f p) i w

theorem mode_gap (P : ProbabilityMeasure Ω) (q : Plan β) (C : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j t}
      {y z : Contact (Space Ω) β} {f : H} {p : ℝ},
      Schedule W a n M → Schedule W b n' M → Same a b → Same b a →
      i ≤ a.r.k → j ≤ b.r.k → Solution a i t y → Solution b j t z → Screen.Near y.a β →
      Paid W a n i → Paid W b n' j → a.r.logPoint i ≤ -(η*M)/2 → b.r.logPoint j ≤ -(η*M)/2 →
      Chargeable (supply P) (modeResponse y f p) a.τ C η M →
      Chargeable (supply P) (modeResponse z f p) b.τ C η M →
      (∫ w, |modeValue y f p w - modeValue z f p w| ∂supply P) ≤
        2*Real.exp (-(η*M)/60) := by
  filter_upwards [mode_dominant P q C hη hη'] with M h
  intro W m a b n n' i j t y z f p sa sb he hf hi hj hy hz hn ha hb ht ht' hu hv
  have hn' : Screen.Near z.a β := hy.symbol.trans (he.symbol.trans hz.symbol.symm) ▸ hn
  obtain ⟨F,hF,hF',h₁,hf'⟩ := h sa sb he hj hy hz hn hb ht' hu
  obtain ⟨G,hG,hG',h₂,hg'⟩ := h sb sa hf hi hz hy hn' ha ht hv
  have hh (w) : |modeValue y f p w - modeValue z f p w| ≤ F w + G w :=
    abs_sub_le_iff.mpr ⟨(h₁ w).trans (le_add_of_nonneg_right (hG' w)),
      (h₂ w).trans (le_add_of_nonneg_left (hF' w))⟩
  refine (integral_mono (((mode_integrable P y hn q.short f p).sub'
    (mode_integrable P z hn' q.short f p)).abs) (hF.add hG) hh).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hF hG,two_mul]
  exact add_le_add hf' hg'

end Critical.Shield.Reset
