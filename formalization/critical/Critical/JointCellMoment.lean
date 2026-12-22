import Critical.JointCellJump
import FixedMass.PhysicalNonlinearPointResmoothing

/-! Local moment estimates with an explicitly integrated deterministic
spatial weight. No independence within a pair of rows is needed. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


def Moment (μ : Measure Z) (p : ℕ) (X : Z → ℝ) (A : ℝ) : Prop :=
  Integrable (fun z => |X z|^p) μ ∧ (∫ z, |X z|^p ∂μ) ≤ A^p

namespace Moment

theorem mono (h : Moment μ p F A) (ha : 0 ≤ A) (hab : A ≤ B) :
    Moment μ p F B :=
  ⟨h.1,h.2.trans (pow_le_pow_left₀ ha hab _)⟩

theorem dom (h : Moment μ p F A) (hd : 0 ≤ d) (hg : Measurable G)
    (he : ∀ z, |G z| ≤ d*|F z|) : Moment μ p G (d*A) := by
  have hh (z) : |G z|^p ≤ d^p*|F z|^p :=
    (pow_le_pow_left₀ (abs_nonneg _) (he z) p).trans_eq (mul_pow _ _ _)
  have hi := h.1.const_mul (d^p)
  have hi' : Integrable (fun z => |G z|^p) μ :=
    hi.mono' (hg.abs.pow_const p).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ |G z|^p)]
      exact hh z)
  refine ⟨hi',(integral_mono hi' hi hh).trans ?_⟩
  rw [integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

theorem divide (h : Moment μ p F (d*A)) (hd : 0 < d) (hf : Measurable F) :
    Moment μ p (fun z => F z/d) A := by
  have hh := h.dom (inv_nonneg.mpr hd.le) (hf.div_const d) (fun z => by
    rw [abs_div,abs_of_pos hd,div_eq_inv_mul])
  rwa [inv_mul_cancel_left₀ hd.ne'] at hh

theorem pair {Y : Z → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hy : Measurable Y) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hx : Moment μ (2*p) F (a*A)) (hz : Moment μ (2*p) G (b*A))
    (h : ∀ z, |Y z| ≤ d*|F z| * |G z|) :
    Moment μ p Y (d*a*b*A^2) := by
  have h₁ := hx.divide ha hf
  have h₂ := hz.divide hb hg
  refine integral_abs_pow_le_of_local_envelope_product μ hy
    (by positivity : 0 ≤ d*a*b) (.of_forall fun z => ?_) p h₁.1 h₂.1 h₁.2 h₂.2
  rw [abs_div,abs_div,abs_of_pos ha,abs_of_pos hb]
  refine (h z).trans_eq ?_
  field_simp
  ring

variable [IsProbabilityMeasure μ]

theorem average {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (hp : 0 < p) (hA : 0 ≤ A) (X : Z → T → ℝ) (hX : Measurable (uncurry X))
    (h : ∀ x, Moment μ p (fun z => X z x) A) :
    Moment μ p (fun z => ∫ x, X z x ∂ν) (ν.real univ*A) :=
  integral_abs_nonlinearWeightedSpatialAverage_pow_le_of_uniform_moments μ ν X hX hA hp h

theorem weighted {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (hp : 0 < p) (hA : 0 ≤ A) (X : Z → T → ℝ) (hX : Measurable (uncurry X))
    (ρ : T → ℝ) (hr : Measurable ρ) (hr' : Integrable ρ ν) (hpos : ∀ x, 0 < ρ x)
    (h : ∀ x, Moment μ p (fun z => X z x) (ρ x*A)) :
    Moment μ p (fun z => ∫ x, X z x ∂ν) ((∫ x, ρ x ∂ν)*A) := by
  let m := ν.withDensity (fun x => ENNReal.ofReal (ρ x))
  have hm : m univ = ENNReal.ofReal (∫ x, ρ x ∂ν) := by
    unfold m
    rw [ofReal_integral_eq_lintegral_ofReal hr' (.of_forall fun x => (hpos x).le),
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  letI : IsFiniteMeasure m := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  have he : m.real univ = ∫ x, ρ x ∂ν := by
    rw [measureReal_def,hm,ENNReal.toReal_ofReal (integral_nonneg (fun x => (hpos x).le))]
  let Y (z : Z) (x : T) := X z x/ρ x
  have hY : Measurable (uncurry Y) := hX.div (hr.comp measurable_snd)
  have hg (x) : Moment μ p (fun z => Y z x) A :=
    (h x).divide (hpos x) (hX.comp (measurable_id.prodMk measurable_const))
  have hh (z) : (∫ x, Y z x ∂m) = ∫ x, X z x ∂ν := by
    unfold m
    rw [integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpos x).le,smul_eq_mul]
    exact mul_div_cancel₀ (X z x) (hpos x).ne'
  have hu := average m hp hA Y hY hg
  simp_rw [hh,he] at hu
  exact hu

end Moment

end Critical.Shield.Alarm.OffBall.Source.Arc
