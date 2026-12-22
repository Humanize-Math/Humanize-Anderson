import Critical.TransitArcLegGaussian

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegSmoothSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegSmoothFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegSmoothProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)

theorem kernel_universal (hw : 0 < w) (ha : 0 ≤ A) (hr : 0 < r)
    (h : ∀ p q : UnitTorus, dist p x ≤ w → dist q y ≤ w →
      ‖physicalHeatSmoothedKernel hr M (p,q)‖ ≤ A) :
    Real.sqrt (kernelPower x y w hr M) ≤ (4*w)^4*A := by
  have hi : Integrable (fun p => ‖physicalHeatSmoothedKernel hr M p‖^2) (kernelBox x y w) :=
    ((continuous_physicalHeatSmoothedKernel hr M).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (z : UnitTorus) : ∀ᵐ p ∂(ν₁).restrict (testing w z), dist p z ≤ w :=
    ae_restrict_mem (show MeasurableSet (testing w z) from measurableSet_closedBall)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  refine le_trans (integral_mono_ae hi (integrable_const (A^2)) ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (he x),
      Measure.quasiMeasurePreserving_snd.ae (he y)] with p hx hy
    exact pow_le_pow_left₀ (norm_nonneg _) (h _ _ hx hy) 2
  rw [integral_const,smul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (kernelBox_volume hw x y) (sq_nonneg _)

theorem flat_spatial :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 →
      SpatialPair (stripHeat flatLeg (w^2)) w 1 B := by
  obtain ⟨C,hc,h⟩ := gaussian_flat
  refine ⟨4^4*C,by positivity,?_⟩
  intro w hw hu x y u v hx hy
  have hr : 0 < w^2/1024 := by positivity
  rw [flat_half (sq_pos_of_pos hw) hr]
  refine (kernel_pair hr 1 hx hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
  have he : Real.sqrt (kernelPower y x w hr 1) ≤
      (4*w)^4*(C/w^4*Real.exp (-(1:ℝ)*(dist y x/w))) := by
    refine kernel_universal hw (by positivity) hr ?_
    intro p q hp hq
    rw [physicalHeatSmoothedKernel_one_eq,show w^2/1024+w^2/1024 = w^2/512 by ring]
    exact h hw hu p q hp hq
  refine he.trans_eq ?_
  rw [dist_comm y x]
  field_simp
  ring

theorem flat_smooth :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ k : Grid 4, frequency k ≤ 128 →
      SmoothAt (Trajectory.FirstContact.Outer.Modulation.shift k)
        (stripHeat flatLeg t) (Real.sqrt t) B := by
  obtain ⟨C,hc,h⟩ := flat_spatial
  have hp : 0 ≤ shellFactor 1 := by
    have hh₀ := packing_nonneg 1
    have hh₁ := packing_nonneg (1/2)
    have hh₂ := packing_nonneg (1/2/2)
    unfold shellFactor
    positivity
  refine ⟨C*shellFactor 1,by positivity,?_⟩
  intro t ht hu k hk
  have hw := Real.sqrt_pos.mpr ht
  have hu' := Real.sqrt_le_one.mpr hu
  have hh : SpatialPair (stripHeat flatLeg t) (Real.sqrt t) 1 C := by
    have hh' : SpatialPair (stripHeat flatLeg ((Real.sqrt t)^2)) (Real.sqrt t) 1 C :=
      fun {_ _ _ _} hx hy => h hw hu' hx hy
    rw [Real.sq_sqrt ht.le] at hh'
    exact fun {_ _ _ _} hx hy => hh' hx hy
  exact hh.smooth k hc hw hu' zero_lt_one hk

end Critical.LinearFlow.Meter
