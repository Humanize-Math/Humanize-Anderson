import Critical.AnnulusCovariance
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularSupportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ξ : Type*} [MeasurableSpace Ξ] {ξ : Measure Ξ} {W : WhiteNoiseLaw ξ P}
    {X : Ω → E} {J : Lp ℝ 2 ξ →L[ℝ] E}


namespace LinearNoise

/-- Only directions in the closed range are relevant; no positivity
of the Fourier transform of the mollifier is required. -/
def space (J : Lp ℝ 2 ξ →L[ℝ] E) : Submodule ℝ E :=
  (LinearMap.range J.toLinearMap).topologicalClosure

omit [MeasurableSpace E] in
theorem space_closed (J : Lp ℝ 2 ξ →L[ℝ] E) : IsClosed (space J : Set E) :=
  isClosed_closure

omit [MeasurableSpace E] in
theorem space_mem (J : Lp ℝ 2 ξ →L[ℝ] E) (m) : J m ∈ space J :=
  subset_closure (s:=(LinearMap.range J.toLinearMap : Set E)) ⟨m,rfl⟩

omit [MeasurableSpace E] in
theorem separates {x : E} (hx : x ∉ space J) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ.comp J = 0 ∧ ℓ x ≠ 0 := by
  obtain ⟨ℓ,u,hu,hx'⟩ := geometric_hahn_banach_closed_point
    (space J).convex (space_closed J) hx
  have ht := hu 0 (space J).zero_mem
  rw [map_zero] at ht
  refine ⟨ℓ,?_,(ht.trans hx').ne'⟩
  ext m
  change ℓ (J m) = 0
  by_contra hn
  have hk := hu _ ((space J).smul_mem (u/ℓ (J m)) (space_mem J m))
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn] at hk
  exact lt_irrefl _ hk

variable [CompleteSpace E] (b : LinearNoise W X J) (hi : MemLp X 2 P)

include b hi in
theorem annihilator (ℓ : E →L[ℝ] ℝ) (h : ℓ.comp J = 0) : ∀ᵐ z ∂P, ℓ (X z) = 0 := by
  have he := b.functional hi ℓ
  have h₀ := b.functional hi 0
  rw [h] at he
  rw [ContinuousLinearMap.zero_comp] at h₀
  filter_upwards [he,h₀] with z h₁ h₂
  exact h₁.symm.trans h₂

include b hi in
theorem supported [SecondCountableTopology E] : ∀ᵐ z ∂P, X z ∈ space J := by
  let I := {ℓ : E →L[ℝ] ℝ | ℓ.comp J = 0}
  let U (ℓ : I) := {x : E | ℓ.val x ≠ 0}
  obtain ⟨T,ht,hu⟩ := isOpen_iUnion_countable U
    (fun ℓ => isOpen_ne_fun ℓ.val.continuous continuous_const)
  have he : ∀ᵐ z ∂P, ∀ i ∈ T, (i : I).val (X z) = 0 :=
    (ae_ball_iff ht).mpr (fun i _ => b.annihilator hi i.val i.property)
  filter_upwards [he] with z hz
  by_contra hn
  obtain ⟨ℓ,hℓ,hx⟩ := separates hn
  have hm : X z ∈ ⋃ i, U i := mem_iUnion.mpr ⟨⟨ℓ,hℓ⟩,hx⟩
  rw [← hu] at hm
  obtain ⟨i,hit,hi'⟩ := mem_iUnion₂.mp hm
  exact hi' (hz i hit)

end LinearNoise
end Critical.Tangent.Cylindrical
