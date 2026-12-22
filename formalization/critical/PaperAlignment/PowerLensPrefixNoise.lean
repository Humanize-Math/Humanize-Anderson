import PaperAlignment.PowerLensPrefixBase
import Critical.TangentSlotTerm

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance prefixNoiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Raw
open Channel Even.Pieces
open Critical.Shield.Method.Vary.Gauge.Board
set_option Elab.async false
variable {l : ℕ}

def ThroughLevel (l : ℕ) (v : Directions n) := ∀ j : ℕ, l < j → coord n j v = 0

variable [StandardBorelSpace Ω]

theorem prefix_scalar {v : Directions n} (hv : ThroughLevel l v) :
    ∀ᵐ z ∂(ν₀).prod ν₀, scalarSample W v (prefixJoin l z) = scalarSample W v z.1 := by
  have hz : ∀ᵐ z ∂(P : Measure Ω), W.evaluate 0 z = 0 := by
    simpa [Gauss.ofWhite] using (Gauss.ofWhite W).scalar 0 0
  have he (k : Fin n) := (Seed.projection P k).quasiMeasurePreserving.ae hz
  have hh := (scalarSample_ae W v).and (ae_all_iff.mpr he)
  filter_upwards [(prefixJoin_law P l).quasiMeasurePreserving.ae hh,
    Measure.quasiMeasurePreserving_fst.ae hh] with z h₁ h₂
  rw [h₁.1,h₂.1]
  change (∑ j : Fin n, W.evaluate (v j) (prefixJoin l z j)) = ∑ j : Fin n, W.evaluate (v j) (z.1 j)
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val ≤ l
  · rw [prefixJoin,if_pos hj]
  have h₃ : v j = 0 := by
    have hu := hv j (lt_of_not_ge hj)
    rw [coord,dif_pos j.isLt] at hu
    exact hu
  rw [h₃,h₁.2,h₂.2]
local instance prefixNoiseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance prefixNoiseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable (a : Fin n → Channel) {j : RealTorusL2 →ₗᵢ[ℝ] Directions n}

theorem prefix_field (h : ∀ u, ThroughLevel l (j u)) :
    ∀ᵐ z ∂(ν₀).prod ν₀, Raw.localField W a j (prefixJoin l z) = Raw.localField W a j z.1 := by
  refine agree_dual (μ := (ν₀).prod ν₀) (X := fun z : (ℕ → Ω) × (ℕ → Ω) => Raw.localField W a j (prefixJoin l z))
    (Y := fun z : (ℕ → Ω) × (ℕ → Ω) => Raw.localField W a j z.1) ?_
  intro L
  have he := projected_field W j L
  have ht : ThroughLevel l (Channel.project j (probe (fullShift a) L)) := h _
  filter_upwards [(prefixJoin_law P l).quasiMeasurePreserving.ae he,
    Measure.quasiMeasurePreserving_fst.ae he,prefix_scalar W ht] with z h₁ h₂ hz
  exact h₁.symm.trans (hz.trans h₂)

variable [Nonempty Ω]

theorem prefix_primitive (h : ∀ u, ThroughLevel l (j u))
    {F : Tape a → ℝ} (hf : Measurable F) (hi : Integrable (fun z => F (Raw.localField W a j z)^2) ν₀) :
    ∀ᵐ z ∂(ν₀).prod ν₀, primitive W a j F (prefixJoin l z) = primitive W a j F z.1 := by
  refine agree_dual (μ := (ν₀).prod ν₀) (X := fun z : (ℕ → Ω) × (ℕ → Ω) => primitive W a j F (prefixJoin l z))
    (Y := fun z : (ℕ → Ω) × (ℕ → Ω) => primitive W a j F z.1) ?_
  intro L
  have he := integralSample_ae W (X := Raw.localField W a j) (j := j) Filter.EventuallyEq.rfl hf hi L
  filter_upwards [(prefixJoin_law P l).quasiMeasurePreserving.ae he,
    Measure.quasiMeasurePreserving_fst.ae he,prefix_field W a h] with z h₁ h₂ hz
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  change integralSample W (Raw.localField W a j) F _ (prefixJoin l z) =
    integralSample W (Raw.localField W a j) F _ z.1
  simp only [integralSample,hz]


variable {Γ I : Type} [MeasurableSpace Γ] {a : Fin n → Channel} {A : ℝ}

theorem Readings.prefix_term (v : Readings a Γ I A) (d : Stencil Γ I n A)
    (t : Γ) (p : I × I)
    (hr : ∀ u, ThroughLevel l (d.region p.1 t u)) (hc : ThroughLevel l (d.h p.2 t)) :
    ∀ᵐ z ∂(ν₀).prod ν₀, (v.motion W d).term t p (prefixJoin l z) = (v.motion W d).term t p z.1 := by
  have hf : Measurable (v.F W d p.1 t) := (v.measured_F W d p.1).comp measurable_prodMk_left
  have hu := prefix_primitive W a hr hf (v.price W d p.1 t).1
  have hh := ((v.realize W d).local_test p.1 t).and ((v.realize W d).identity p.1 t)
  filter_upwards [(prefixJoin_law P l).quasiMeasurePreserving.ae hh,
    Measure.quasiMeasurePreserving_fst.ae hh,hu,prefix_field W a hr,prefix_scalar W hc]
    with z h₁ h₂ h₃ h₄ h₅
  simp only [Motion.term,motion,h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄,h₅]

end Raw
end Critical.Tangent.Cylindrical
end
