import Critical.SpatialFourthCorridor

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthOnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthOnProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


open scoped ContinuousMap
variable {U V : Set UnitTorus}

theorem restricted_active (hu : MeasurableSet U) (hv : MeasurableSet V)
    (Q : C(UnitTorus,ℝ)) (h : ∀ x ∉ V, Q x = 0) :
    restricted U Q = restricted (U ∩ V) Q := by
  apply (sq_eq_sq₀ (restricted_nn _ _) (restricted_nn _ _)).mp
  rw [restricted_sq,restricted_sq,← integral_indicator hu,← integral_indicator (hu.inter hv)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ V
  · by_cases h : x ∈ U
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show x ∈ U ∩ V from ⟨h,hx⟩)]
    rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (show x ∉ U ∩ V from fun hx => h hx.1)]
  · simp [Set.indicator,hx,h x hx]

theorem restricted_bound (Q P : C(UnitTorus,ℝ)) (h : 0 < R+2*w)
    (hu : MeasurableSet U) (link : ∀ x ∈ U, region x R w ⊆ V)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ x, |P x| ≤ A*mass x R w Q+B) :
    restricted U P ≤ 2*(A*(4*(R+2*w))^2*restricted V Q+B) := by
  have h₀ := restricted_nn V Q
  have hi := (mass_integrable Q R w).restrict (s:=U)
  have hh : Integrable (fun y => (P y)^2) ((ν).restrict U) :=
    (P.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : UnitTorus) : P x^2 ≤ 2*A^2*(mass x R w Q)^2 + 2*B^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (hp x) 2
    rw [sq_abs] at H
    linarith only [H,sq_nonneg (A*mass x R w Q-B)]
  have hs := integral_mono hh ((hi.const_mul (2*A^2)).add (integrable_const (2*B^2))) he
  simp only [Pi.add_apply,integral_add (hi.const_mul (2*A^2)) (integrable_const (2*B^2)),
    integral_const_mul,integral_const,smul_eq_mul] at hs
  have H := mass_restricted Q h hu link
  have hb : 2*(((ν).restrict U).real Set.univ * B^2) ≤ 2*B^2 := by
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ?_) (by norm_num)
    rw [Measure.real,Measure.restrict_apply_univ]
    exact (measureReal_mono (μ:=ν) (Set.subset_univ U)).trans_eq (by simp [Measure.real])
  apply (sq_le_sq₀ (restricted_nn _ _) (by positivity : 0 ≤ 2*(A*(4*(R+2*w))^2*restricted V Q+B))).mp
  rw [restricted_sq U P]
  refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 2*A^2)) hb).trans ?_)
  nlinarith only [sq_nonneg (A*(4*(R+2*w))^2*restricted V Q),sq_nonneg B,
    mul_nonneg (by positivity : 0 ≤ A*(4*(R+2*w))^2*restricted V Q) hB]

end Gate
end Critical.Shield.Spatial
