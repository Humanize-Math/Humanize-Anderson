import Critical.TransitArcEarlyCharge
import Critical.MeterAbsolute
import Critical.ResetPhysical

/-! Common radius, possibly different masses. The operator bound on the
two initial potentials is the only term involving their difference.
The two histories of active sets need not coincide. -/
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

structure Common (a b : Course (Space Ω) m) (D : ℝ) : Prop where
  symbol : a.a = b.a
  nonneg : 0 ≤ D
  start : ∀ w, ‖(a.pre 0).V w - (b.pre 0).V w‖ ≤ D
  left : a.τ ≤ 9*b.τ
  right : b.τ ≤ 9*a.τ

theorem Common.symm (h : Common a b D) : Common b a D :=
  ⟨h.symbol.symm,h.nonneg,fun w => by rw [norm_sub_rev]; exact h.start w,h.right,h.left⟩

theorem Common.initial (h : Common a b D) (hw : ∀ w, ‖u w‖ ≤ C) (w : Space Ω) :
    Energy b u 0 w - Energy a u 0 w ≤ D*C^2 := by
  let T := (b.pre 0).V w - (a.pre 0).V w
  have hh : ‖T‖ ≤ D := h.symm.start w
  rw [Energy,Energy,← Complex.sub_re,← inner_sub_right,← ContinuousLinearMap.sub_apply]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc
    _ ≤ C*(D*C) := mul_le_mul (hw w)
      (((T.le_opNorm _).trans (mul_le_mul hh (hw w) (norm_nonneg _) h.nonneg)))
      (norm_nonneg _) ((norm_nonneg _).trans (hw w))
    _ = _ := by ring

/-- A common inequality for arbitrary observations dominated by the two
variational comparisons. Both insertion prices are derived from the
actual masks, with an independent early decay parameter η. -/
theorem common_budget (P : ProbabilityMeasure Ω) (q : Plan β) (C : ℝ)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ M in atTop, ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {m : Method q.setup} {a b : Course (Space Ω) m} {n n' i j D}
      {u v : Space Ω → UnitTorusL2} {F : Space Ω → ℝ},
      Schedule W a n M → Schedule W b n' M → Common a b D →
      i ≤ a.r.k → j ≤ b.r.k → Paid W a n i → Paid W b n' j →
      a.r.logPoint i ≤ -(η*M)/2 → b.r.logPoint j ≤ -(η*M)/2 →
      Chargeable (supply P) u a.τ C η M → Chargeable (supply P) v b.τ C η M →
      (∀ w, ‖u w‖ ≤ C) → (∀ w, ‖v w‖ ≤ C) →
      Integrable F (supply P) →
      (∀ w, F w ≤ Energy b u j w - Energy a u i w) →
      (∀ w, -F w ≤ Energy a v i w - Energy b v j w) →
      (∫ w, |F w| ∂supply P) ≤ D*C^2 + 2*Real.exp (-(η*M)/60) := by
  filter_upwards [aggregate_before P q C hη hη'] with M h
  intro W m a b n n' i j D u v F sa sb he hi hj ha hb ht ht' hu hv h₁ h₂ hf hx hy
  obtain ⟨G,hG,hg,hp⟩ := h sb hj hb ht' he.left hu
  obtain ⟨H,hH,hh,hq⟩ := h sa hi ha ht he.right hv
  have hdom (w) : |F w| ≤ D*C^2 + (G w + H w) := by
    have hg' := (sub_nonneg.mpr (sb.increasing u j w)).trans (hg w)
    have hh' := (sub_nonneg.mpr (sa.increasing v i w)).trans (hh w)
    apply abs_le.mpr
    constructor
    · linarith only [hy w,he.symm.initial h₂ w,hh w,sb.increasing v j w,hg']
    · linarith only [hx w,he.initial h₁ w,hg w,sa.increasing u i w,hh']
  refine (integral_mono hf.abs ((integrable_const (D*C^2)).add (hG.add hH)) hdom).trans ?_
  simp only [Pi.add_apply]
  have hi' : Integrable (fun w => G w + H w) (supply P) := hG.add hH
  rw [integral_add (integrable_const _) hi']
  rw [integral_add hG hH,
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,two_mul]
  exact add_le_add le_rfl (add_le_add hp hq)

end Critical.Shield.Reset
