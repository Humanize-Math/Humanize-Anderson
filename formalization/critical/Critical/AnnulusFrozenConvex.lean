import Critical.AnnulusFrozenAdd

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
local instance annulusFrozenConvexInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

variable {Λ Δ : Type} [MeasurableSpace Λ] [MeasurableSpace Δ] {u v : ℝ}

def blend (π : ProbabilityMeasure Λ) (τ : ProbabilityMeasure Δ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) : ProbabilityMeasure (Λ ⊕ Δ) :=
  ⟨ENNReal.ofReal u • ((π : Measure Λ).map Sum.inl) +
    ENNReal.ofReal v • ((τ : Measure Δ).map Sum.inr),by
    constructor
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      Measure.map_apply measurable_inl MeasurableSet.univ,
      Measure.map_apply measurable_inr MeasurableSet.univ,preimage_univ,preimage_univ,
      measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
      ← ENNReal.ofReal_add hu hv,hs,ENNReal.ofReal_one]⟩

theorem label_meas {X : Λ → Tape → ℝ} {Y : Δ → Tape → ℝ}
    (hx : Measurable (Function.uncurry X)) (hy : Measurable (Function.uncurry Y)) :
    Measurable (Function.uncurry (Sum.elim X Y)) := by
  let e := MeasurableEquiv.sumProdDistrib Λ Δ Tape
  have he : Function.uncurry (Sum.elim X Y) =
      Sum.elim (Function.uncurry X) (Function.uncurry Y) ∘ e := by
    funext p
    obtain ⟨i,z⟩ := p
    cases i <;> rfl
  rw [he]
  exact (hx.sumElim hy).comp e.measurable

theorem integral_blend {X : Λ → Tape → ℝ} {Y : Δ → Tape → ℝ} (z : Tape)
    (π : ProbabilityMeasure Λ) (τ : ProbabilityMeasure Δ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (hm : Measurable (Function.uncurry (Sum.elim X Y)))
    (hx : Integrable (fun i => X i z) (π : Measure Λ))
    (hy : Integrable (fun i => Y i z) (τ : Measure Δ)) :
    (∫ i, Sum.elim X Y i z ∂(blend π τ hu hv hs : Measure (Λ ⊕ Δ))) =
      u*(∫ i, X i z ∂(π : Measure Λ)) + v*(∫ i, Y i z ∂(τ : Measure Δ)) := by
  have hi : Measurable (fun i => Sum.elim X Y i z) := hm.comp measurable_prodMk_right
  have ha := (integrable_map_measure hi.aestronglyMeasurable
    (measurable_inl (β := Δ)).aemeasurable).mpr hx
  have hb := (integrable_map_measure hi.aestronglyMeasurable
    (measurable_inr (α := Λ)).aemeasurable).mpr hy
  simp only [blend,ProbabilityMeasure.coe_mk]
  rw [integral_add_measure (ha.smul_measure ENNReal.ofReal_ne_top)
    (hb.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    integral_map measurable_inl.aemeasurable hi.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hi.aestronglyMeasurable]
  simp only [Sum.elim_inl,Sum.elim_inr,ENNReal.toReal_ofReal hu,
    ENNReal.toReal_ofReal hv,smul_eq_mul]

variable {F G : Tape → ℝ}

theorem RawMajor.convex (h : RawMajor W ρ p F a b r) (hp : p ≠ 0)
    (g : RawMajor W ρ p G a b r) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    RawMajor W ρ p (fun z => u*F z + v*G z) a b r := by
  obtain ⟨hf,ha,Λ₁,m,π,X,R,i,hX,hx,l,h₁,h₂,hR,hi⟩ := h
  obtain ⟨hg,_,Δ₁,n,τ,Y,S,j,hY,hy,k,h₁',h₂',hS,hj⟩ := g
  letI : MeasurableSpace Λ₁ := m
  letI : MeasurableSpace Δ₁ := n
  have hm := label_meas hX hY
  have ht := Bound.sections (F := fun u : Tape × Λ₁ => X u.2 u.1)
    (ρ := (π : Measure Λ₁)) (μ := tapeLaw W) hp ha (hX.comp measurable_swap).aestronglyMeasurable h₁
  have hw := Bound.sections (F := fun u : Tape × Δ₁ => Y u.2 u.1)
    (ρ := (τ : Measure Δ₁)) (μ := tapeLaw W) hp ha (hY.comp measurable_swap).aestronglyMeasurable h₁'
  have hc := (hR.norm.scale u).add (hS.norm.scale v) hp
  rw [Real.norm_of_nonneg hu,Real.norm_of_nonneg hv,← add_mul,hs,one_mul] at hc
  refine ⟨(measurable_const.mul hf).add (measurable_const.mul hg),ha,Λ₁ ⊕ Δ₁,inferInstance,
    blend π τ hu hv hs, Sum.elim X Y,fun z => u*‖R z‖+v*‖S z‖,
    (measurable_const.mul i.norm).add (measurable_const.mul j.norm),hm,?_,?_,?_,?_,hc,?_⟩
  · rintro (t|t)
    · exact hx t
    · exact hy t
  · rintro (t|t)
    · exact l t
    · exact k t
  · rintro (t|t)
    · exact h₁ t
    · exact h₁' t
  · rintro (t|t)
    · exact h₂ t
    · exact h₂' t
  filter_upwards [hi,hj,(ht.integral hp).prod_right_ae,(hw.integral hp).prod_right_ae]
    with z h₃ h₄ ht' hw'
  rw [integral_blend z π τ hu hv hs hm ht' hw',
    Real.norm_of_nonneg (add_nonneg (mul_nonneg hu (norm_nonneg _)) (mul_nonneg hv (norm_nonneg _)))]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hv]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₃ hu)
    (mul_le_mul_of_nonneg_left h₄ hv)).trans_eq ?_
  simp only [mul_add]
  exact add_add_add_comm _ _ _ _

end Pieces
end Critical.Tangent.Even
