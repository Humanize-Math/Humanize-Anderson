import Critical.TransitArcLegTailLink

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcTailPairSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcTailPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcTailPairProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)



variable {α β C : ℝ}


theorem heat_pair_sum (h : SpatialPair M w β A)
    (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ) (hα : 2*κ ≤ α) (hβ : κ ≤ β) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hf : LocalHeat u x b α B) (hg : LocalHeat v y b α C) :
    ‖⟪M u,v⟫_ℂ‖ ≤ A*B*C*Real.exp (-κ*(dist x y/w))*(packing κ)^2 := by
  let Z := A*B*C*Real.exp (-κ*(dist x y/w))
  have hz : 0 ≤ Z := by unfold Z; positivity
  have he : ⟪M u,v⟫_ℂ = ∑ i, ∑ j, ⟪M (slice b i u),slice b j v⟫_ℂ := by
    simp_rw [← inner_sum,slice_sum]
    rw [← sum_inner,← map_sum,slice_sum]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      heat_link_pair h hw hk hα hβ ha hb hc hf hg i j)).trans ?_)
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (decay_sum b hw hu hk x) hz)
    (decay_sum b hw hu hk y) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (mul_nonneg hz (packing_nonneg _))

theorem spatial_kernel (hk : 0 < κ) (hκ : 2*κ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∀ (hr : 0 < w^2/512)
      {M : Op} {β A : ℝ}, SpatialPair M w β A → κ ≤ β → 0 ≤ A →
      ∀ p q : UnitTorus, ‖physicalHeatSmoothedKernel hr M (p,q)‖ ≤
        B*A/w^4 * Real.exp (-κ*(dist p q/w)) := by
  obtain ⟨C,hc,h⟩ := slice_heat
  refine ⟨C^2*(packing κ)^2,by positivity,?_⟩
  intro w hw hu hr M β A hg hβ ha p q
  obtain ⟨b⟩ := Seed.cover hw
  change ‖⟪physicalHeatVector hr p,M (physicalHeatVector hr q)⟫_ℂ‖ ≤ _
  rw [norm_inner_symm]
  have hv (x) : LocalHeat (physicalHeatVector hr x) x b 1 (C/w^2) := fun i => h hw hu hr b i x
  refine (heat_pair_sum hg hw hu hk hκ hβ ha (by positivity) (by positivity) (hv q) (hv p)).trans_eq ?_
  rw [dist_comm q p]
  ring

end Critical.LinearFlow.Meter
