import Critical.AnnulusBlock
import Critical.AnnulusAngles

/-! The terminal affine observation yields the required line and rotation identities. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open Critical.Sampling
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


variable {B : Type} [MeasurableSpace B] [NormedAddCommGroup B] [BorelSpace B]
  [SecondCountableTopology B] [BorelSpace E] [SecondCountableTopology E]
  {β : Measure B} [IsProbabilityMeasure β] {μ : Measure E} [IsProbabilityMeasure μ]
local notation "γ" => gaussianReal 0 1


variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Y N : Ω → ℝ} {U : Ω → H} [NormedSpace ℝ B] {T : Ω → B} {I : H →L[ℝ] B} {a : H}

namespace Block
variable (b : Block P β μ ξ J Y N U) (c : b.f.Chart)

structure Represents (b : Block P β μ ξ J Y N U) (T : Ω → B) (I : H →L[ℝ] B) (a : H) where
  F : E →L[ℝ] B
  directions : F.comp J = I.comp b.inclusion
  reads : ∀ᵐ z ∂P, T z = b.f.env z + F (b.f.code z) + b.f.scalar z • I a

omit [BorelSpace B] [SecondCountableTopology B] [IsProbabilityMeasure β] in
theorem Represents.visible (s : b.Represents T I a) :
    ∀ᵐ p ∂((coin.prod β).prod μ).prod γ, T (c.sample p) = p.1.1.2 + s.F p.1.2 + p.2 • I a := by
  filter_upwards [c.observed,c.law.quasiMeasurePreserving.ae s.reads] with p hp ht
  rw [ht,hp.1,hp.2.1,hp.2.2]

omit [BorelSpace B] [SecondCountableTopology B] [IsProbabilityMeasure β] in
theorem Represents.energy (s : b.Represents T I a) :
    Integrable (fun z => ‖s.F z.1‖^2) (μ.prod coin) := by
  have hh : MeasurePreserving Prod.fst (μ.prod coin) μ :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have he := (hh.integrable_comp b.d.second.aestronglyMeasurable).mpr b.d.second
  refine (he.const_mul (‖s.F‖^2)).mono'
    (((s.F.continuous.norm.measurable.comp measurable_fst).pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _),Function.comp_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (s.F.le_opNorm p.1) _

omit [BorelSpace B] [SecondCountableTopology B] [IsProbabilityMeasure β] in
theorem Represents.fresh_read (s : b.Represents T I a) (ℓ : B →L[ℝ] ℝ) :
    ∀ᵐ z ∂μ.prod coin, b.d.W.evaluate (((ℓ.comp I).comp b.inclusion).adjoint 1) z =
      ℓ (s.F z.1) := by
  have hh : (ℓ.comp I).comp b.inclusion = (ℓ.comp s.F).comp J := by
    change ℓ.comp (I.comp b.inclusion) = ℓ.comp (s.F.comp J)
    rw [s.directions]
  rw [hh]
  exact b.d.reads (ℓ.comp s.F)

theorem spin (c : b.f.Chart) (s : b.Represents T I a) :
    Nonempty (Spin (b.region c) T I a) := by
  refine ⟨fun p : (ℝ × B) × E => p.1.2 + s.F p.2,?_,fun p : (ℝ × B) × E => s.F p.2,
    fun z : E × ℝ => s.F z.1,(s.F.continuous.measurable.comp measurable_fst).stronglyMeasurable,
    s.energy b,s.fresh_read b,?_⟩
  · exact (Measure.ae_ae_of_ae_prod (s.visible b c)).mono fun _ hz =>
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hz
  · have hh := angle_ae (swirlTurn (coin.prod β) μ b.d.rotate) (s.visible b c)
    filter_upwards [hh] with t ht
    filter_upwards [ht] with p hp
    have hu (u : ℝ)
        (he : T (c.sample ((swirl u p).1,t)) =
          (swirl u p).1.1.2 + s.F (swirl u p).1.2 + t • I a) :
        T (c.sample ((swirl u p).1,t)) = T (c.sample (p.1,t)) +
          (Real.cos u - 1) • s.F p.1.2 - Real.sin u • s.F p.2.1 := by
      rw [he,hp.1]
      simp only [swirl,spinPair,map_sub,map_smul,sub_smul,one_smul]
      abel
    refine ⟨hu Turn.stop hp.2.1,hp.2.2.mono ?_⟩
    intro u hv
    refine ⟨hu u hv,?_⟩
    exact (map_add s.F _ _).trans (congrArg₂ (· + ·) (map_smul s.F (Real.sin u) p.1.2)
      (map_smul s.F (Real.cos u) p.2.1))

end Block

end Critical.Tangent.Cylindrical

