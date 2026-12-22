import Critical.FastCompact

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastLimitOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Tight
variable {T : ℝ → Op} {K : Set E₀} {r : ℝ}

def coeff (i j : I) (R : Op) := ⟪e i,R (e j)⟫_ℂ

theorem coeff_cont (i j : I) : Continuous (coeff i j) :=
  (innerSL ℂ (e i)).continuous.comp (ContinuousLinearMap.apply ℂ E₀ (e j)).continuous

theorem coeff_ext {R S : Op} (h : ∀ i j, coeff i j R = coeff i j S) :
    R = S := by
  have he (j : I) : R (e j) = S (e j) := by
    refine sub_eq_zero.mp (null_of_entries _ fun i => ?_)
    rw [inner_sub_right,sub_eq_zero]
    exact h i j
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext i
  have hu : R.adjoint (e i) = S.adjoint (e i) := by
    refine sub_eq_zero.mp (null_of_entries _ fun j => ?_)
    rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right,he,sub_self]
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left,hu]

theorem limit {l : Filter ℝ} [l.IsCountablyGenerated] [l.NeBot]
    (hk : IsCompact K)
    (hK : ∀ᶠ u in l, Symmetric (T u) ∧ ∀ v : E₀, ‖v‖ = 1 → T u v ∈ K)
    (h : ∀ i j, ∃ d : ℂ, Tendsto (fun u => coeff i j (T u)) l (𝓝 d)) :
    ∃ R : Op, Tendsto T l (𝓝 R) := by
  choose D hD using h
  have seq {u : ℕ → ℝ} (hu : Tendsto u atTop l) :
      ∃ R : Op, Tendsto (T ∘ u) atTop (𝓝 R) ∧ ∀ i j, coeff i j R = D i j := by
    obtain ⟨R,hR⟩ := cauchySeq_tendsto_of_complete
      (cauchy (T := T ∘ u) hk (hu.eventually hK)
        (fun i j => ((hD i j).comp hu).cauchySeq))
    exact ⟨R,hR,fun i j => tendsto_nhds_unique
      (((coeff_cont i j).tendsto _).comp hR) ((hD i j).comp hu)⟩
  obtain ⟨u,hu⟩ := l.exists_seq_tendsto
  obtain ⟨R,_,hR⟩ := seq hu
  refine ⟨R,tendsto_iff_seq_tendsto.mpr fun w hw => ?_⟩
  obtain ⟨S,hS,he⟩ := seq hw
  rwa [show R = S from coeff_ext (fun i j => (hR i j).trans (he i j).symm)]

theorem differentiable
    (hk : IsCompact K)
    (hK : ∀ᶠ u in 𝓝[≠] r, Symmetric (slope T r u) ∧ ∀ v : E₀, ‖v‖ = 1 → slope T r u v ∈ K)
    (h : ∀ i j, DifferentiableAt ℝ (fun u => coeff i j (T u)) r) :
    DifferentiableAt ℝ T r := by
  have hh (i j : I) : ∃ d : ℂ, Tendsto (fun u => coeff i j (slope T r u)) (𝓝[≠] r) (𝓝 d) := by
    have hu := hasDerivAt_iff_tendsto_slope.mp (h i j).hasDerivAt
    refine ⟨_,hu.congr fun u => ?_⟩
    simp only [slope_def_module,coeff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ← Complex.coe_smul,inner_smul_right,inner_sub_right,smul_eq_mul]
  obtain ⟨R,hR⟩ := limit (T := slope T r) hk hK hh
  exact (hasDerivAt_iff_tendsto_slope.mpr hR).differentiableAt

end Tight
end Critical.LinearFlow.Meter

