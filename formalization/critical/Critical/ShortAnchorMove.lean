import Critical.ShortFeatureTests
import Critical.ShortRunShift

/-! Common translation of both heat endpoints is implemented by the
coupling of the actual masked layers. Only the nuisance inverse with
the short screening time is used. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


def along (x : UnitTorus) (p : Ends) := (x+p.1,x+p.2)

private theorem commutes (q : RealAxis.HeatSymbol) (s : ℝ) (x : UnitTorus)
    (u : UnitTorusL2) :
    q.L s (torusTranslationIsometry x u) = torusTranslationIsometry x (q.L s u) := by
  have he : torusTranslateOperator x (q.L s) = q.L s := by
    unfold RealAxis.HeatSymbol.L
    exact torusTranslateOperator_fourierMultiplier _ _ _ _
  rw [← he,torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply,he]

private theorem at_shift (x : UnitTorus) {v u : Ω × ℝ} (hc : ∀ f : UnitTorusDomain,
    (b.atLayer y.m).A u (b.p.translateDomain x f) =
      torusTranslationIsometry x ((b.atLayer y.m).A v f)) (p : Ends) :
    field hw ((d₀).V u) (along x p) = field hw ((d₀).V v) p := by
  have hg (f : UnitTorusL2) :
      y.G u (torusTranslationIsometry x f) = torusTranslationIsometry x (y.G v f) := by
    let l : UnitTorusDomain := ⟨y.G v f,(y.inverse v).inDomain f⟩
    have hu : y.T v l = f := (y.inverse v).apply_inverse f
    have he : y.T u (b.p.translateDomain x l) = torusTranslationIsometry x f := by
      conv_rhs => rw [← hu]
      rw [ShortAt.T,ShortAt.T,RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply,
        hc,b.p.translateDomain_coe,commutes,map_add]
    rw [← he,(y.inverse u).inverse_apply,b.p.translateDomain_coe]
  have hu (f : UnitTorusL2) (hf : f ∈ UnitTorusDomain) :
      y.U u (torusTranslationIsometry x f) = torusTranslationIsometry x (y.U v f) := by
    let l : UnitTorusDomain := ⟨f,hf⟩
    have hd := hc l
    have h₀ : b.p.translateDomain x l = relocate x l := by
      apply Subtype.ext
      rw [b.p.translateDomain_coe,relocate_coe]
    have ht : Transports x (reference b.p).D (reference b.p).D := by
      rw [reference,← matrixKinetic_eq_heat (matrixCube_of_upper b.p.symm b.p.cube)]
      exact transport_matrix _ _
    rw [Sample.apply,Sample.apply,y.base u y.m y.stop,map_add,h₀,ht l,relocate_coe] at hd
    exact add_left_cancel hd
  let f := physicalHeatVector (L := 1) (smoothing_pos hw) p.2
  have hm : f ∈ UnitTorusDomain := (physicalHeatDomain (smoothing_pos hw) p.2).property
  have hv : (d₀).V u (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((d₀).V v f) := by
    change (((w^2:ℝ):ℂ) • (-y.U u + y.U u*y.G u*y.U u) : UnitTorusOperator)
      (torusTranslationIsometry x f) = torusTranslationIsometry x
        ((((w^2:ℝ):ℂ) • (-y.U v + y.U v*y.G v*y.U v) : UnitTorusOperator) f)
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,hu f hm,hg,
      hu _ ((y.inverse v).inDomain _),map_add,map_neg,map_smul]
  simp only [field,physicalHeatSmoothedKernel,along,← physicalHeatVector_translate]
  rw [hv,(torusTranslationIsometry x).inner_map_map]

theorem field_coupling (h : ShiftLayers b) (x : UnitTorus) :
    ∃ π : Measure ((Ω × ℝ) × (Ω × ℝ)),
      MeasurePreserving Prod.fst π (μ₀) ∧ MeasurePreserving Prod.snd π (μ₀) ∧
      ∀ᵐ u ∂π, ∀ p : Ends, field hw ((d₀).V u.2) (along x p) = field hw ((d₀).V u.1) p := by
  obtain ⟨π,h₁',h₂,hπ⟩ := h.coupling x
  exact ⟨π,⟨measurable_fst,h₁'⟩,⟨measurable_snd,h₂⟩,hπ.mono fun _ he =>
    at_shift y hw h₁ z x (h.stages y.evolution he.1 he.2 y.m y.stop)⟩

end Critical.ShortTest.ShortAt
