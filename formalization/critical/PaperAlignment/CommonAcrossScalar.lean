import PaperAlignment.CommonAcrossBudget

/-! Two independent plans and screening methods at common input noise and parameters. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAcrossScalarUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

theorem across_mode (P : ProbabilityMeasure Ω) (q q' : Plan β) (C : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {m' : Method q'.setup} {a : Course (Space Ω) m} {b : Course (Space Ω) m'} {n n' i j D t}
      {y z : Contact (Space Ω) β} {f : UnitTorusL2} {p : ℝ},
      Schedule W a n M → Schedule W b n' M → Across a b D →
      i ≤ a.r.k → j ≤ b.r.k → Paid W a n i → Paid W b n' j →
      Solution a i t y → Solution b j t z → Screen.Near y.a β →
      a.r.logPoint i ≤ -(η*M)/2 → b.r.logPoint j ≤ -(η*M)/2 →
      Chargeable (supply P) (modeResponse y f p) a.τ C η M →
      Chargeable (supply P) (modeResponse z f p) b.τ C η M →
      (∀ w, ‖modeResponse y f p w‖ ≤ C) → (∀ w, ‖modeResponse z f p w‖ ≤ C) →
      (∫ w, |modeValue y f p w - modeValue z f p w| ∂supply P) ≤
        D*C^2 + 2*Real.exp (-(η*M)/60) := by
  filter_upwards [across_budget P q q' C hη hη'] with M h
  intro W m m' a b n n' i j D t y z f p sa sb he hi hj ha hb hy hz hn ht ht' hu hv h₁ h₂
  have ha' := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht'' := neg_injective (hy.time.trans hz.time.symm)
  have hn' : Screen.Near z.a β := ha' ▸ hn
  refine h sa sb he hi hj ha hb ht ht' hu hv h₁ h₂
    ((mode_integrable P y hn q.short f p).sub' (mode_integrable P z hn' q.short f p)) ?_ ?_
  · intro w
    have hh := y.fixed_diagonal_upper z hn q.short ha' ht'' f p w
    dsimp only at hh
    rw [hy.phase,hz.phase] at hh
    exact hh
  · intro w
    have hh := z.fixed_diagonal_upper y hn' q.short ha'.symm ht''.symm f p w
    dsimp only at hh
    rw [hy.phase,hz.phase] at hh
    rw [neg_sub]
    exact hh

theorem across_constant (P : ProbabilityMeasure Ω) (q q' : Plan β)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {m' : Method q'.setup} {a : Course (Space Ω) m} {b : Course (Space Ω) m'} {n n' i j D t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Across a b D →
      i ≤ a.r.k → j ≤ b.r.k → Paid W a n i → Paid W b n' j →
      Solution a i t y → Solution b j t z →
      a.r.logPoint i ≤ -(η*M)/2 → b.r.logPoint j ≤ -(η*M)/2 →
      Chargeable (supply P) y.response a.τ (2/β) η M →
      Chargeable (supply P) z.response b.τ (2/β) η M →
      (∫ w, |Alarm.Kernel.constant y.field w - Alarm.Kernel.constant z.field w| ∂supply P) ≤
        D*(2/β)^2 + 2*Real.exp (-(η*M)/60) := by
  filter_upwards [across_budget P q q' (2/β) hη hη'] with M h
  intro W m m' a b n n' i j D t y z sa sb he hi hj ha hb hy hz ht ht' hu hv
  have ha' := hy.symbol.trans (he.symbol.trans hz.symbol.symm)
  have ht'' := neg_injective (hy.time.trans hz.time.symm)
  refine h sa sb he hi hj ha hb ht ht' hu hv hy.response hz.response
    ((hy.integrable P).sub' (hz.integrable P)) ?_ ?_
  · intro w
    have hh := y.upper_price z ha' ht'' hy.unit w
    rw [hy.phase,hz.phase] at hh
    exact hh
  · intro w
    have hh := z.upper_price y ha'.symm ht''.symm hz.unit w
    rw [hy.phase,hz.phase] at hh
    rw [neg_sub]
    exact hh


local notation "E₀" => torusOperatorMode 1 (0:Grid 4)

structure GapAcross (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m) (b : Course (Space Ω) m')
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

private theorem mean_gap_across {F G : Space Ω → ℝ} (hf : Integrable F (supply P))
    (hg : Integrable G (supply P)) (t : ℝ) :
    |radiusTime t * (∫ w, F w ∂supply P) - radiusTime t * (∫ w, G w ∂supply P)| ≤
      radiusTime t * (∫ w, |F w - G w| ∂supply P) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ radiusTime t from sq_nonneg _),
    ← integral_sub hf hg]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)

theorem across_scalar (P : ProbabilityMeasure Ω) (q q' : Plan β)
    (hη : β ≤ η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {m' : Method q'.setup} {a : Course (Space Ω) m} {b : Course (Space Ω) m'} {n n' i j D t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Across a b D →
      Face a t i → Face b t j → Paid W a n i → Paid W b n' j →
      Solution a i t y → Solution b j t z → Screen.Near y.a β → t ≤ -(η*M)/2 →
      Chargeable (supply P) y.response a.τ (2/β) β M →
      Chargeable (supply P) z.response b.τ (2/β) β M →
      Chargeable (supply P) y.fixedResponse a.τ (4/β) β M →
      Chargeable (supply P) z.fixedResponse b.τ (4/β) β M →
      GapAcross P a b i j t D η M y z := by
  have hp := q.beta.trans_le hη
  filter_upwards [across_mode P q q' (4/β) hp hη',across_constant P q q' hp hη',
    eventually_ge_atTop (0:ℝ)] with M h₁ h₂ hm
  intro W m m' a b n n' i j D t y z sa sb he hi hj ha hb hy hz hn ht hu hv hu' hv'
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
    exact (mean_gap_across (hy.integrable P) (hz.integrable P) t).trans hmoving
  · rw [fixed_average P y hn q.short,fixed_average P z hn' q.short]
    exact (mean_gap_across (mode_integrable P y hn q.short E₀ y.base⁻¹)
      (mode_integrable P z hn' q.short E₀ z.base⁻¹) t).trans hfixed

end Critical.Shield.Reset
