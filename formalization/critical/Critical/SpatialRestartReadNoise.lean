import Critical.SpatialRestartRead
import Critical.TangentSlotTerm

noncomputable section
namespace Critical.Tangent
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance restartSharedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 215000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {n l : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The two marginals have the original law, and the same raw coordinates
are observed at each saved time, without conditioning on any later noise. -/
structure SharedPrefix
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (l : ℕ)
    (U : Set UnitTorus) (μ : Measure ((ℕ → Ω) × (ℕ → Ω))) : Prop where
  left : MeasurePreserving Prod.fst μ ν₀
  right : MeasurePreserving Prod.snd μ ν₀
  test : ∀ i ≤ l, ∀ {u : RealTorusL2}, Cylindrical.Local.Supported u U →
    ∀ᵐ z ∂μ, W.evaluate u (z.1 i) = W.evaluate u (z.2 i)

namespace Cylindrical.Raw
open Channel Even.Pieces
variable {U : Set UnitTorus} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} (q : SharedPrefix W l U μ)

def Saved (l : ℕ) (U : Set UnitTorus) (v : Directions n) : Prop :=
  InSlot U v ∧ ∀ i : Fin n, l < i.val → v i = 0

include q
theorem saved_coord {v : Directions n} (hv : Saved l U v) (j : Fin n) :
    ∀ᵐ z ∂μ, W.evaluate (v j) (z.1 j) = W.evaluate (v j) (z.2 j) := by
  by_cases hj : j.val ≤ l
  · exact q.test j hj (hv.1 j)
  rw [hv.2 j (not_le.mp hj)]
  have he : ∀ᵐ z ∂(P : Measure Ω), W.evaluate 0 z = 0 := by
    simpa [Gauss.ofWhite] using (Gauss.ofWhite W).scalar 0 0
  have hh := (Seed.projection P j).quasiMeasurePreserving.ae he
  filter_upwards [q.left.quasiMeasurePreserving.ae hh, q.right.quasiMeasurePreserving.ae hh]
    with z h₁ h₂
  exact h₁.trans h₂.symm

theorem saved_scalar {v : Directions n} (hv : Saved l U v) :
    ∀ᵐ z ∂μ, scalarSample W v z.1 = scalarSample W v z.2 := by
  filter_upwards [q.left.quasiMeasurePreserving.ae (scalarSample_ae W v),
    q.right.quasiMeasurePreserving.ae (scalarSample_ae W v),
    ae_all_iff.mpr (fun j => saved_coord q hv j)] with z h₁ h₂ h
  rw [h₁,h₂]
  change (∑ j : Fin n, W.evaluate (v j) (z.1 j)) = ∑ j : Fin n, W.evaluate (v j) (z.2 j)
  exact Finset.sum_congr rfl fun j _ => h j


local instance restartSharedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance restartSharedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable (a : Fin n → Channel) {j : RealTorusL2 →ₗᵢ[ℝ] Directions n}

theorem saved_field (h : ∀ u, Saved l U (j u)) :
    ∀ᵐ z ∂μ, Raw.localField W a j z.1 = Raw.localField W a j z.2 := by
  refine agree_dual (μ := μ) (X := fun z : (ℕ → Ω) × (ℕ → Ω) => Raw.localField W a j z.1)
    (Y := fun z : (ℕ → Ω) × (ℕ → Ω) => Raw.localField W a j z.2) ?_
  intro L
  have he := projected_field W j L
  have ht : Saved l U (Channel.project j (probe (fullShift a) L)) := h _
  filter_upwards [q.left.quasiMeasurePreserving.ae he,
    q.right.quasiMeasurePreserving.ae he,saved_scalar q ht] with z h₁ h₂ hz
  exact h₁.symm.trans (hz.trans h₂)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem saved_primitive (h : ∀ u, Saved l U (j u))
    {F : Tape a → ℝ} (hf : Measurable F) (hi : Integrable (fun z => F (Raw.localField W a j z)^2) ν₀) :
    ∀ᵐ z ∂μ, primitive W a j F z.1 = primitive W a j F z.2 := by
  refine agree_dual (μ := μ) (X := fun z : (ℕ → Ω) × (ℕ → Ω) => primitive W a j F z.1)
    (Y := fun z : (ℕ → Ω) × (ℕ → Ω) => primitive W a j F z.2) ?_
  intro L
  have he := integralSample_ae W (X := Raw.localField W a j) (j := j) Filter.EventuallyEq.rfl hf hi L
  filter_upwards [q.left.quasiMeasurePreserving.ae he,
    q.right.quasiMeasurePreserving.ae he,saved_field q a h] with z h₁ h₂ hz
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  change integralSample W (Raw.localField W a j) F _ z.1 =
    integralSample W (Raw.localField W a j) F _ z.2
  simp only [integralSample,hz]

variable {Γ I : Type} [MeasurableSpace Γ] {b : Fin n → Channel} {A : ℝ}
theorem Readings.saved_term (v : Readings b Γ I A) (d : Stencil Γ I n A)
    (t : Γ) (p : I × I)
    (hr : ∀ u, Saved l U (d.region p.1 t u)) (hc : Saved l U (d.h p.2 t)) :
    ∀ᵐ z ∂μ, (v.motion W d).term t p z.1 = (v.motion W d).term t p z.2 := by
  have hf : Measurable (v.F W d p.1 t) := (v.measured_F W d p.1).comp measurable_prodMk_left
  have hu := saved_primitive q b hr hf (v.price W d p.1 t).1
  have hh := ((v.realize W d).local_test p.1 t).and ((v.realize W d).identity p.1 t)
  filter_upwards [q.left.quasiMeasurePreserving.ae hh,
    q.right.quasiMeasurePreserving.ae hh,hu,saved_field q b hr,saved_scalar q hc]
    with z h₁ h₂ h₃ h₄ h₅
  simp only [Motion.term,motion,h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄,h₅]

end Cylindrical.Raw
end Critical.Tangent
