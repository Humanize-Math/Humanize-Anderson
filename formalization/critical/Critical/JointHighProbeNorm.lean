import Critical.JointHighTrack

/-! Compact weighted pairs normalized at the observation scale,
with smoothing up to the delayed time and arbitrary center. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan

def profile (b : Look Ω m) (j : ℕ)
    (e : Endpoint) (h : tsupport e.f ⊆ rareCenteredOpenCell (1/Real.exp b.x)) : UnitTorusL2 :=
  letI : Fact (0 < (1:ℝ)/Real.exp b.x) := ⟨one_div_pos.mpr (Real.exp_pos _)⟩
  terminalSmoothing (1/8) (b.pastTime j) (by norm_num) (b.a.r.pos _)
    (unitCoarseTestL2 (rarePhysicalOuterTest (1/Real.exp b.x) e.regular.continuous e.compact h))

theorem weighted (q : Plan β) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {m : Method q.setup}
      (v : Look Ω m) (j : ℕ), v.prev j < v.j → v.j ≤ v.a.r.k → v.a.r.t v.j ≤ radiusTime v.x →
      ∀ e g : Endpoint, ∀ (he : tsupport e.f ⊆ rareCenteredOpenCell (1/Real.exp v.x))
      (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/Real.exp v.x)), 0 < Scan.weight e g →
        ∃ d : Scan.Probe (Real.exp v.x) T, d.stop = v.date j ∧ ∀ V, d.eval V =
          (Scan.weight e g)⁻¹ * Flux.pair (v.profile j e he) (v.profile j g hg) V := by
  obtain ⟨T,hT,ht⟩ := exists_rarePhysicalOuterResidual_unit_bound (show (0:ℝ) ≤ 1 by norm_num)
  refine ⟨T,hT,?_⟩
  intro m v j hj hk h₀ e g he hg hw
  let L' := 1/Real.exp v.x
  letI : Fact (0 < L') := ⟨one_div_pos.mpr (Real.exp_pos _)⟩
  let f' (_ : Unit) := rarePhysicalOuterTest L' e.regular.continuous e.compact he
  let g' (_ : Unit) := rarePhysicalOuterTest L' g.regular.continuous g.compact hg
  let a (_ : Unit) := (Scan.weight e g)⁻¹
  let u (_ : Unit) := 1/8*v.pastTime j
  have hp : 0 < v.pastTime j := v.a.r.pos _
  have hu (i : Unit) : 0 ≤ u i := by unfold u; positivity
  have heq : L'⁻¹ = Real.exp v.x := by rw [show L' = 1/Real.exp v.x from rfl,one_div,inv_inv]
  have hwin (x : ℝ) (hx : x ≤ v.date j) :
      1/8*v.pastTime j-radiusTime x/8 ∈ Icc 0 (1*(L'⁻¹)^2) := by
    have hh : radiusTime x ≤ v.pastTime j := by
      rw [← date_time _ _ (hj.trans_le hk)]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hx) _
    have hv : v.pastTime j ≤ radiusTime v.x := (v.a.r.increasing hj hk).trans h₀
    rw [heq,one_mul]
    change _ ∈ Icc 0 (radiusTime v.x)
    exact ⟨by linarith only [hh],by linarith only [hv,hp,Mass.pos x]⟩
  refine ⟨⟨v.date j,physicalMixedHeatTensorFunctional a f' g' u u hu hu,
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
      profile,terminalSmoothing_eq_torusFourierHeat]
    rfl



theorem smooth_profile (b : Look Ω m) (j : ℕ) (ω : Space Ω)
    (e : Endpoint) (h : tsupport e.f ⊆ rareCenteredOpenCell (1/Real.exp b.x)) :
    b.smooth j e.test = torusTranslationIsometry b.u
      ((((Real.exp b.x)⁻¹:ℝ):ℂ) • b.profile j e h) := by
  letI : Fact (0 < (1:ℝ)/Real.exp b.x) := ⟨one_div_pos.mpr (Real.exp_pos _)⟩
  have hv : (b.window ω).view = chart b.u (1/Real.exp b.x) := by
    unfold Window.view
    congr 1
    rw [length_eq,one_div]
  let S := terminalSmoothing (1/8) (b.pastTime j) (by norm_num) (b.a.r.pos _)
  have he (f : UnitTorusL2) : S (torusTranslationIsometry b.u f) =
      torusTranslationIsometry b.u (S f) := by
    unfold S
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [terminalSmoothing_repr,Stay.repr_shift,Stay.repr_shift,terminalSmoothing_repr,← mul_assoc]
  rw [← b.input_eq _ ω,input,hv,Flux.chart_endpoint _ _ e h]
  change S (torusTranslationIsometry b.u _) = _
  rw [he,map_smul,← one_div (Real.exp b.x)]
  rfl

end PointCut.Look
end Critical.Shield.Method
