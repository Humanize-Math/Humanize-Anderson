import Critical.AnnulusFrozenCenter

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenSumInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

variable {Λ Δ : Type} [MeasurableSpace Λ] [MeasurableSpace Δ]

def fair (π : ProbabilityMeasure Λ) (τ : ProbabilityMeasure Δ) : ProbabilityMeasure (Λ ⊕ Δ) :=
  ⟨(2:ℝ≥0∞)⁻¹ • (((π : Measure Λ).map Sum.inl) + ((τ : Measure Δ).map Sum.inr)),by
    constructor
    rw [Measure.smul_apply,Measure.add_apply,Measure.map_apply measurable_inl MeasurableSet.univ,
      Measure.map_apply measurable_inr MeasurableSet.univ,preimage_univ,preimage_univ,
      measure_univ,measure_univ,smul_eq_mul,one_add_one_eq_two,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

def tags (X : Λ → Tape → ℝ) (Y : Δ → Tape → ℝ) (i : Λ ⊕ Δ) (z : Tape) :=
  2 * Sum.elim X Y i z

theorem tags_meas {X : Λ → Tape → ℝ} {Y : Δ → Tape → ℝ}
    (hx : Measurable (Function.uncurry X)) (hy : Measurable (Function.uncurry Y)) :
    Measurable (Function.uncurry (tags X Y)) := by
  let e := MeasurableEquiv.sumProdDistrib Λ Δ Tape
  have he : Function.uncurry (tags X Y) = (fun z =>
      2 * Sum.elim (Function.uncurry X) (Function.uncurry Y) (e z)) := by
    funext p
    obtain ⟨i,z⟩ := p
    cases i <;> rfl
  rw [he]
  exact measurable_const.mul ((hx.sumElim hy).comp e.measurable)

theorem integral_tags {X : Λ → Tape → ℝ} {Y : Δ → Tape → ℝ} (z : Tape)
    (π : ProbabilityMeasure Λ) (τ : ProbabilityMeasure Δ)
    (hm : Measurable (Function.uncurry (tags X Y)))
    (hx : Integrable (fun i => X i z) (π : Measure Λ))
    (hy : Integrable (fun i => Y i z) (τ : Measure Δ)) :
    (∫ i, tags X Y i z ∂(fair π τ : Measure (Λ ⊕ Δ))) =
      (∫ i, X i z ∂(π : Measure Λ)) + ∫ i, Y i z ∂(τ : Measure Δ) := by
  have hi : Measurable (fun i => tags X Y i z) := hm.comp measurable_prodMk_right
  have ha := (integrable_map_measure hi.aestronglyMeasurable
    (measurable_inl (β := Δ)).aemeasurable).mpr (hx.const_mul 2)
  have hb := (integrable_map_measure hi.aestronglyMeasurable
    (measurable_inr (α := Λ)).aemeasurable).mpr (hy.const_mul 2)
  simp only [fair,ProbabilityMeasure.coe_mk]
  rw [integral_smul_measure,integral_add_measure ha hb,
    integral_map measurable_inl.aemeasurable hi.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hi.aestronglyMeasurable]
  simp only [tags,Sum.elim_inl,Sum.elim_inr,integral_const_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,smul_eq_mul]
  ring

omit [MeasurableSpace Λ] [MeasurableSpace Δ] in
theorem tag_bound {X : Λ → Tape → ℝ} {Y : Δ → Tape → ℝ}
    (hx : ∀ i, Bound (tapeLaw W) p (X i) a) (hy : ∀ i, Bound (tapeLaw W) p (Y i) b)
    (i : Λ ⊕ Δ) : Bound (tapeLaw W) p (tags X Y i) (2*max a b) := by
  have he : ‖(2:ℝ)‖ = 2 := by norm_num
  cases i with
  | inl i => simpa only [smul_eq_mul,he] using ((hx i).mono (le_max_left a b)).scale 2
  | inr i => simpa only [smul_eq_mul,he] using ((hy i).mono (le_max_right a b)).scale 2

end Pieces
end Critical.Tangent.Even
