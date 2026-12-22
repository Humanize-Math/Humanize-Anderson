import Critical.TangentSlotBill
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
namespace Critical.Tangent.Even.Pieces
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance spatialRestartTwinUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

namespace Twin
variable {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [StandardBorelSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {hm : m ≤ m₀}
    {X : α → ℝ} {Y : α × α → ℝ} {p : ℕ} {a r : ℝ}

omit [StandardBorelSpace α] in
private theorem choose_le {P : α → Prop} (hp : ∀ᵐ z ∂μ, P z) (hi : Integrable X μ) :
    ∃ z, P z ∧ X z ≤ ∫ w, X w ∂μ := by
  by_contra hv
  apply (measure_le_integral_pos hi).ne'
  exact measure_mono_null (fun z hz h => hv ⟨z,h,hz⟩) (ae_iff.mp hp)

/-- Choose a successful copy with cost at most its conditional average.
The comparison may depend on the pair of samples and the choice is never
differentiated or integrated. -/
theorem conditional_choice (h : Bound (law μ hm) p Y r) (hp : p ≠ 0)
    (hu : Integrable X μ) {F : α → ℝ → Prop}
    (hmn : ∀ z, ∀ {a b}, a ≤ b → F z a → F z b)
    (he : ∀ᵐ z ∂law μ hm, F z.1 (X z.2 + ‖Y z‖)) :
    ∃ Q : α → ℝ, Bound μ p Q r ∧ ∀ᵐ z ∂μ, F z ((μ[X | m]) z + ‖Q z‖) := by
  let Q z := ∫ w, ‖Y (z,w)‖ ∂kernel μ hm z
  have hi : Integrable Y (μ ⊗ₘ kernel μ hm) := h.integral hp
  obtain ⟨hi',hQ⟩ := (Measure.integrable_compProd_iff hi.1).mp hi
  refine ⟨Q,avg h.norm hp hQ.1 (.of_forall fun _ => rfl),?_⟩
  have hu' : Integrable (fun z : α × α => X z.2) (μ ⊗ₘ kernel μ hm) :=
    ((second μ hm).integrable_comp hu.1).mpr hu
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hu,
    ((Measure.integrable_compProd_iff hu'.1).mp hu').1,hi',Measure.ae_ae_of_ae_compProd he]
    with z hz hx hy he
  change Integrable X (kernel μ hm z) at hx
  obtain ⟨w,hw,hg⟩ := choose_le he (hx.add hy.norm)
  simp only [Pi.add_apply] at hg
  rw [integral_add hx hy.norm] at hg
  rw [hz]
  exact hmn z (hg.trans (add_le_add le_rfl (le_abs_self (Q z)))) hw

end Twin

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r e : ℝ} {Y : (ℕ → Ω) → ℝ} {Z : (ℕ → Ω) × (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable [StandardBorelSpace Ω]

theorem local_choice {x : UnitTorus} {F : (ℕ → Ω) → ℝ → Prop}
    (ha : Bound ν₀ 128 Y a) (hb : Bound ν₀ 256 Y b)
    (hr : Bound (twins W (Metric.closedBall x ρ)) 128 Z r) (he : 0 ≤ e)
    (hmn : ∀ z, ∀ {a b}, a ≤ b → F z a → F z b)
    (h : ∀ᵐ z ∂twins W (Metric.closedBall x ρ), F z.1 (Y z.2 + ‖Z z‖)) :
    ∃ (G : Tape → ℝ) (Q : (ℕ → Ω) → ℝ), RawMajor W ρ 128 G a b e ∧ Bound ν₀ 128 Q r ∧
      ∀ᵐ z ∂ν₀, F z (‖G (project W z)‖ + ‖Q z‖) := by
  let m := rawInfo W (Metric.closedBall x ρ)
  obtain ⟨Q,hQ,hf⟩ := Twin.conditional_choice (hm:=m.le) hr (by decide)
    (ha.integral (by decide)) hmn h
  have hs : Measurable[m.space] ((ν₀)[Y | m.space]) := stronglyMeasurable_condExp.measurable
  obtain ⟨G,hG,hg,heq⟩ := code_local (W := W) (U := Metric.closedBall x ρ) hs
  have ha' := Twin.saved ha (by decide) m.le
  have hb' := Twin.saved hb (by decide) m.le
  rw [heq] at ha' hb' hf
  refine ⟨G,Q,RawMajor.single hG hG hg (code_bound hG ha') (code_bound hG hb') ?_,hQ,?_⟩
  · simp only [sub_self]
    exact Bound.zero.mono he
  exact hf.mono fun z hz => hmn z (add_le_add (le_abs_self _) le_rfl) hz

end Critical.Tangent.Even.Pieces
