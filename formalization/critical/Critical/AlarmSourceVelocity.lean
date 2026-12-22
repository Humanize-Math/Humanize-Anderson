import Critical.AlarmSourceCost

/-! On every physical smooth piece the actual velocity is an observable
with the same symmetry as the screened field. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance sourceVelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Mass

theorem repr_connector (a : RealAxis.HeatSymbol) (x : ℝ) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (connector a x u) k =
      (multiplier a x k : ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [connector,ContinuousLinearMap.smul_apply,← Complex.coe_smul,map_smul,
    lp.coeFn_smul,Pi.smul_apply,heat_repr a (pos x),smul_eq_mul,← mul_assoc,
    ← Complex.ofReal_mul,multiplier]

theorem connector_symm (a : RealAxis.HeatSymbol) (x : ℝ) (u v : UnitTorusL2) :
    ⟪connector a x u,v⟫_ℂ = ⟪u,connector a x v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (connector a x u),← e.inner_map_map u,lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (connector a x u) k,e v k⟫_ℂ = ⟪e u k,e (connector a x v) k⟫_ℂ
  simp only [e,repr_connector,← smul_eq_mul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

end Mass

namespace Visit.Retained
variable (r : v.Retained)


local notation "N" => v.p.i.length
local notation "x₀" => r.logRadius 0


theorem observable_velocity (h : v.p.Origin W φ L B) {j : ℕ} (hj : j ≤ r.k)
    {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Mass.Observable (r.velocity j x) := by
  obtain ⟨A,hA⟩ := (r.observable h hj hx).bound
  refine ⟨r.measurable_velocity h.regular hj hx unitVector,
    ⟨|A| * ‖connector v.p.a x‖ * |A|,?_⟩,?_⟩
  · intro z
    have hu := (hA z).trans (le_abs_self _)
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) hu (norm_nonneg _) (by positivity))
  · intro z
    simp only [velocity,ContinuousLinearMap.mul_apply,r.field_symm h hj hx,connector_symm]

structure SourceControl (H κ : ℝ) : Prop where
  positive : 0 ≤ H
  crude : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |r.level j x| ≤ H/Real.sqrt N ∧ |r.profile j x| ≤ H/Real.sqrt N/fourthRoot N
  force : ∀ j ≤ r.k, ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    SourceBounds (law P : Measure (Space Ω)) (r.field j x) (r.velocity j x)
      v.p.a x (r.profile j x) (H/N/fourthRoot N)
      (H/N/N + H/N * Real.exp (-(x-x₀))) κ

end Visit.Retained
end Critical.Shield.Alarm
