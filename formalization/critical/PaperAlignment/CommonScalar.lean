import PaperAlignment.CommonBudget
import Critical.TransitArcModeGap

/-! Common radius comparisons of the two rescaled measured observables.
These are L¹ estimates before taking means, for arbitrary masses. -/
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


theorem common_mode (P : ProbabilityMeasure Ω) (q : Plan β) (C : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j D t}
      {y z : Contact (Space Ω) β} {f : UnitTorusL2} {p : ℝ},
      Schedule W a n M → Schedule W b n' M → Common a b D →
      i ≤ a.r.k → j ≤ b.r.k → Paid W a n i → Paid W b n' j →
      Solution a i t y → Solution b j t z → Screen.Near y.a β →
      a.r.logPoint i ≤ -(η*M)/2 → b.r.logPoint j ≤ -(η*M)/2 →
      Chargeable (supply P) (modeResponse y f p) a.τ C η M →
      Chargeable (supply P) (modeResponse z f p) b.τ C η M →
      (∀ w, ‖modeResponse y f p w‖ ≤ C) → (∀ w, ‖modeResponse z f p w‖ ≤ C) →
      (∫ w, |modeValue y f p w - modeValue z f p w| ∂supply P) ≤
        D*C^2 + 2*Real.exp (-(η*M)/60) := by
  filter_upwards [common_budget P q C hη hη'] with M h
  intro W m a b n n' i j D t y z f p sa sb he hi hj ha hb hy hz hn ht ht' hu hv h₁ h₂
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

theorem common_constant (P : ProbabilityMeasure Ω) (q : Plan β)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j D t}
      {y z : Contact (Space Ω) β},
      Schedule W a n M → Schedule W b n' M → Common a b D →
      i ≤ a.r.k → j ≤ b.r.k → Paid W a n i → Paid W b n' j →
      Solution a i t y → Solution b j t z →
      a.r.logPoint i ≤ -(η*M)/2 → b.r.logPoint j ≤ -(η*M)/2 →
      Chargeable (supply P) y.response a.τ (2/β) η M →
      Chargeable (supply P) z.response b.τ (2/β) η M →
      (∫ w, |Alarm.Kernel.constant y.field w - Alarm.Kernel.constant z.field w| ∂supply P) ≤
        D*(2/β)^2 + 2*Real.exp (-(η*M)/60) := by
  filter_upwards [common_budget P q (2/β) hη hη'] with M h
  intro W m a b n n' i j D t y z sa sb he hi hj ha hb hy hz ht ht' hu hv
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

end Critical.Shield.Reset
