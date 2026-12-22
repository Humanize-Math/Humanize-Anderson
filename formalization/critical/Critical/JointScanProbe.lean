import Critical.JointScanPaid
import Critical.AlarmFluxWindow
import FixedMass.RarePhysicalTensorNormalization

/-! Compact weighted test pairs normalized uniformly over all support
boxes. Only the time of the tested earlier point is used to strip
the smoothing, not the larger time of the visit. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

variable {α : ℝ} (ha : 0 < α)

def profile (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (e : Endpoint) (h : tsupport e.f ⊆ rareCenteredOpenCell (1/b.radius)) : UnitTorusL2 :=
  letI : Fact (0 < (1:ℝ)/b.radius) := ⟨one_div_pos.mpr b.radius_pos⟩
  b.heatAt j ha (unitCoarseTestL2 (rarePhysicalOuterTest (1/b.radius)
      e.regular.continuous e.compact h))

def weight (e g : Endpoint) := rareWeightedProbeNorm e.f * rareWeightedProbeNorm g.f

theorem weighted (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {s : Course (Space Ω) m → Prop}
      (v : Visit (law P : Measure (Space Ω)) s) (j : ℕ) (e g : Endpoint)
      (he : tsupport e.f ⊆ rareCenteredOpenCell (1/v.radius))
      (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/v.radius)), 0 < weight e g →
        ∃ d : Probe v.radius T, d.stop = top v j ∧ ∀ V, d.eval V =
          (weight e g)⁻¹ * Flux.pair (profile ha v j e he) (profile ha v j g hg) V := by
  obtain ⟨T,hT,ht⟩ := exists_rarePhysicalOuterResidual_unit_bound (show (0:ℝ) ≤ 1 by norm_num)
  refine ⟨T,hT,?_⟩
  intro s v j e g he hg hw
  let L' := 1/v.radius
  letI : Fact (0 < L') := ⟨one_div_pos.mpr v.radius_pos⟩
  let f' (_ : Unit) := rarePhysicalOuterTest L' e.regular.continuous e.compact he
  let g' (_ : Unit) := rarePhysicalOuterTest L' g.regular.continuous g.compact hg
  let a (_ : Unit) := (weight e g)⁻¹
  let u (_ : Unit) := α*v.stamp j
  have hu (i : Unit) : 0 ≤ u i := mul_nonneg ha.le (v.stamp_pos j).le
  have heq : L'⁻¹ = v.radius := by rw [show L' = 1/v.radius from rfl,one_div,inv_inv]
  have hwin (x : ℝ) (hx : x ≤ top v j) :
      α*v.stamp j-radiusTime x/8 ∈ Icc 0 (1*(L'⁻¹)^2) := by
    have hh : radiusTime x ≤ v.stamp j := by
      rw [← top_time]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx) _
    have hv := v.p.r.increasing (Nat.succ_le_succ (Nat.sub_le v.j j)) v.inside
    change v.stamp j ≤ v.time at hv
    rw [heq,Visit.radius,Real.sq_sqrt (show 0 ≤ v.time from (v.p.r.pos _).le)]
    exact ⟨by linarith only [hh,mul_le_mul_of_nonneg_right h₁ (v.stamp_pos j).le],
      by linarith only [mul_le_mul_of_nonneg_right h₂ (v.stamp_pos j).le,hv,Mass.pos x]⟩
  refine ⟨⟨top v j,physicalMixedHeatTensorFunctional a f' g' u u hu hu,
    physicalResidualTensorTest a f' g' u u,?_,?_,?_⟩,rfl,?_⟩
  · intro x hx y z
    let e' : C(Coordinates 4,ℝ) := ⟨e.f,e.regular.continuous⟩
    let k' : C(Coordinates 4,ℝ) := ⟨g.f,g.regular.continuous⟩
    have hh := ht L' (f := e') (k := k') e.compact g.compact he hg hw (hwin x hx) (hwin x hx) y z
    rw [heq] at hh
    exact hh
  · intro x hx V
    have h' (i : Unit) : radiusTime x/8 ≤ u i := sub_nonneg.mp (hwin x hx).1
    rw [physicalFullKernelCellPairing_residualTensor_eq_operator (Force.eighth x) _ a f' g' u u h' h',
      physicalMixedHeatTensorFunctional_apply]
  · intro Z _ V hm
    exact measurable_physicalMixedHeatTensor_of_measurable_apply V hm a f' g' u u hu hu
  · intro V
    simp only [physicalMixedHeatTensorFunctional_apply,Fintype.sum_unique,Flux.pair_apply,
      profile,Visit.heatAt,terminalSmoothing_eq_torusFourierHeat]
    rfl

theorem input_eq (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (ω : Space Ω)
    (e : Endpoint) (h : tsupport e.f ⊆ rareCenteredOpenCell (1/b.radius)) :
    Flux.input b j ha ω e.test =
      torusTranslationIsometry b.site.z (((b.radius⁻¹:ℝ):ℂ) • profile ha b j e h) := by
  letI : Fact (0 < (1:ℝ)/b.radius) := ⟨one_div_pos.mpr b.radius_pos⟩
  have hv : (b.site.window ω).view = chart b.site.z (1/b.radius) := by
    unfold Window.view
    congr 1
    exact (one_div _).symm
  have he (f : UnitTorusL2) : b.heatAt j ha (torusTranslationIsometry b.site.z f) =
      torusTranslationIsometry b.site.z (b.heatAt j ha f) := by
    unfold Visit.heatAt
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [terminalSmoothing_repr,Stay.repr_shift,Stay.repr_shift,terminalSmoothing_repr,← mul_assoc]
  rw [Flux.input,hv,Flux.chart_endpoint _ _ e h,he,map_smul,← one_div b.radius]
  rfl

end Critical.Shield.Alarm.OffBall.Source.Scan
