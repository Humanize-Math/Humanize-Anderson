import Critical.AnnulusFactors
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A centered local test gives the OU primitive and all the data of an annular region. -/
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
  {Y N : Ω → ℝ} {U : Ω → H}

def FreshNoise.potential (d : FreshNoise ξ μ J) (g : E → ℝ) (x : E) :=
  (swirlTurn coin μ d.rotate).primitive (Turn.stamp d.W) (fun u => g u.2) (0,x)

structure Block (P : Measure Ω) (β : Measure B) (μ : Measure E) (ξ : Measure Ξ)
    (J : Lp ℝ 2 ξ →L[ℝ] E) (Y N : Ω → ℝ) (U : Ω → H)
    [IsProbabilityMeasure μ] where
  d : FreshNoise ξ μ J
  f : Factorization P β μ
  g : E → ℝ
  inclusion : Lp ℝ 2 ξ →L[ℝ] H
  measured : Measurable g
  second : Integrable (fun x => g x ^ 2) μ
  center : (∫ x, g x ∂μ) = 0
  localTest : Y =ᵐ[P] fun z => g (f.code z)
  probe : N =ᵐ[P] f.scalar
  transfer : U =ᵐ[P] fun z => inclusion (d.potential g (f.code z))

omit [NormedAddCommGroup B] [BorelSpace B] [SecondCountableTopology B] in
theorem FreshNoise.potential_eq (d : FreshNoise ξ μ J) (g : E → ℝ)
    (p : (ℝ × B) × E) :
    d.potential g p.2 = (swirlTurn (coin.prod β) μ d.rotate).primitive
      (Turn.stamp d.W) (fun u => g u.2) p := by
  have he : (swirlTurn coin μ d.rotate).pull (fun u => g u.2) (0,p.2) =
      (swirlTurn (coin.prod β) μ d.rotate).pull (fun u => g u.2) p := by
    funext z
    rfl
  classical
  let V (y : (E × ℝ) × ℝ → ℝ) : Lp ℝ 2 ((μ.prod coin).prod Turn.arc) :=
    if h : MemLp y 2 ((μ.prod coin).prod Turn.arc) then h.toLp _ else 0
  exact congrArg (fun y => (Turn.stamp d.W).adjoint (V y)) he

namespace Block
variable (b : Block P β μ ξ J Y N U) (c : b.f.Chart)

def region (c : b.f.Chart) : Tangent.Region P Y N U where
  α := (ℝ × B) × E
  X := E × ℝ
  Ξ := Ξ
  ν := (coin.prod β).prod μ
  ρ := μ.prod coin
  ξ := ξ
  W := b.d.W
  sample := c.sample
  law := c.law
  y p := b.g p.2
  measurable := b.measured.comp measurable_snd
  second := by
    have hh : MeasurePreserving Prod.snd ((coin.prod β).prod μ) μ :=
      ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
    exact (hh.integrable_comp b.second.aestronglyMeasurable).mpr b.second
  centered := by
    rw [← integral_map measurable_snd.aemeasurable b.measured.aestronglyMeasurable,
      Measure.map_snd_prod,measure_univ,one_smul,b.center]
  disjoint := by
    filter_upwards [c.observed,c.law.quasiMeasurePreserving.ae b.localTest,
      c.law.quasiMeasurePreserving.ae b.probe] with p hp ht hn
    exact ⟨ht.trans (congrArg b.g hp.2.1),hn.trans hp.2.2⟩
  r := swirlTurn (coin.prod β) μ b.d.rotate
  fresh := swirl_fresh (coin.prod β) μ b.d.rotate b.measured
  includeLocal := b.inclusion
  representation := by
    filter_upwards [c.observed,c.law.quasiMeasurePreserving.ae b.transfer] with p hp ht
    refine ht.trans ((congrArg (fun x => b.inclusion (b.d.potential b.g x)) hp.2.1).trans ?_)
    exact congrArg b.inclusion (b.d.potential_eq (β:=β) b.g p.1)

omit [NormedAddCommGroup B] [BorelSpace B] [SecondCountableTopology B] in
theorem regular (c : b.f.Chart) (hy : Measurable Y) (hn : Measurable N) :
    (b.region c).Regular := by
  haveI : Fact (1 ≤ (2:ENNReal)) := ⟨by norm_num⟩
  haveI : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SeparableSpace (Lp ℝ 2 ((μ.prod coin).prod Turn.arc)) := inferInstance
  refine ⟨hy,hn,?_,inferInstanceAs (SeparableSpace (Lp ℝ 2 ((μ.prod coin).prod Turn.arc)))⟩
  have hc : MeasurePreserving b.f.code P μ := by
    have ha : MeasurePreserving Prod.fst ((β.prod μ).prod γ) (β.prod μ) :=
      ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
    have hb : MeasurePreserving Prod.snd (β.prod μ) μ :=
      ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
    exact hb.comp (ha.comp b.f.law)
  have he : AEStronglyMeasurable (b.d.potential b.g) μ := by
    have hs : MeasurePreserving Prod.snd (coin.prod μ) μ :=
      ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
    have hv := (swirlTurn coin μ b.d.rotate).measurable_primitive (Turn.stamp b.d.W)
      (b.measured.comp measurable_snd) ((hs.integrable_comp b.second.aestronglyMeasurable).mpr b.second)
    obtain ⟨u,hu⟩ := hv.prodMk_left.exists
    exact hu
  exact (b.inclusion.continuous.comp_aestronglyMeasurable
    (he.comp_quasiMeasurePreserving hc.quasiMeasurePreserving)).congr b.transfer.symm

end Block

end Critical.Tangent.Cylindrical

