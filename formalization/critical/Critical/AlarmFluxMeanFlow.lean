import Critical.AlarmFluxShape
import Critical.AlarmSourceVelocity

/-! Continuity and differentiation of the spatially constant marked
coefficient, and uniform boundedness at each frozen cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

open scoped ComplexConjugate
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

open Trajectory.FirstContact.Contact Scan Collar
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable (r : Scan.Track v)

theorem velocity_control (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    HeatBudget.Controlled (velocity r j x) := by
  obtain ⟨A,hA,hb⟩ := Mark.bounded r h hj
  refine ⟨velocity_meas r h hj hx,⟨A,hA,fun z g =>
    ((velocity r j x z).le_opNorm g).trans (mul_le_mul_of_nonneg_right (hb _ hx z).2 (norm_nonneg _))⟩,?_⟩
  intro z f g
  have he (f g) : ⟪J r j x z f,g⟫_ℂ = ⟪f,J r j x z g⟫_ℂ :=
    Flux.symmetric h (hj.trans r.prior) hx z true _ _
  simp only [velocity,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    inner_add_left,inner_add_right,r.field_symm h hj hx z,he,connector_symm]
  exact add_comm _ _

theorem jump_control (h : v.p.Origin W φ L B) (hmv : MovingProbes m) (hj : j < r.k) :
    let x := r.logRadius (j+1)
    HeatBudget.Controlled (fun z => J r (j+1) x z - J r j x z) := by
  intro x
  have h₁ := (controlJ r h hmv hj (r.outgoing hj)).1
  have h₂ := (controlJ r h hmv hj.le (r.incoming hj)).1
  obtain ⟨A,hA,ha⟩ := h₁.bound
  obtain ⟨B,hB,hb⟩ := h₂.bound
  refine ⟨fun g => (h₁.meas g).sub (h₂.meas g),⟨A+B,by positivity,fun z g =>
    (norm_sub_le _ _).trans ((add_le_add (ha z g) (hb z g)).trans_eq (add_mul _ _ _).symm)⟩,?_⟩
  intro z f g
  simp only [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
  exact congrArg₂ (· - ·) (h₁.symm z f g) (h₂.symm z f g)

def driftJ (j : ℕ) (x : ℝ) :=
  ∫ z, (⟪unitVector,velocity r j x z unitVector⟫_ℂ).re ∂supply P

theorem mode_moments (h : v.p.Origin W φ L B) (hj : j ≤ r.k) :
    let a := r.logRadius j
    let b := r.logRadius (j+1)
    let e := Flux.pair unitVector unitVector
    Nonempty (Moment a b (fun t z => e (J r j t z))) ∧
    Nonempty (Moment a b (fun t z => e (velocity r j t z))) ∧
    ∀ x ∈ Ioo a b, ∀ z, HasDerivAt (fun t => e (J r j t z))
      (e (velocity r j x z)) x := by
  intro a b e
  obtain ⟨C,hC,hb⟩ := bounded r h hj
  have hf (z) : ContinuousOn (fun s => r.field j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    fun s hs => (r.flow h hj hs z).continuousWithinAt
  have hm (z) : ContinuousOn (fun s => J r j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    Flux.continuous h (hj.trans r.prior) z true
  have hv (z) : ContinuousOn (fun s => velocity r j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    (((hm z).mul (continuous_connector _).continuousOn).mul (hf z)).add
      (((hf z).mul (continuous_connector _).continuousOn).mul (hm z))
  refine ⟨⟨⟨‖e‖*C,by positivity,?_,?_,?_⟩⟩,
    ⟨⟨‖e‖*C,by positivity,?_,?_,?_⟩⟩,?_⟩
  · intro x hx z
    rw [← Real.norm_eq_abs]
    exact (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hb _ hx z).1) (norm_nonneg _))
  · intro x hx
    exact Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp (J_meas r h hj hx unitVector))
  · exact fun z => e.continuous.comp_continuousOn (hm z)
  · intro x hx z
    rw [← Real.norm_eq_abs]
    exact (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hb _ hx z).2) (norm_nonneg _))
  · intro x hx
    exact Complex.continuous_re.measurable.comp ((innerSL ℂ unitVector).measurable.comp (velocity_meas r h hj hx unitVector))
  · exact fun z => e.continuous.comp_continuousOn (hv z)
  · intro x hx z
    have hh := Ioo_subset_Icc_self hx
    rw [← velocity_eq r h hj hh z]
    exact e.hasFDerivAt.comp_hasDerivAt x (Flux.derivative h (hj.trans r.prior) hh z true)


theorem meanJ_deriv (h : v.p.Origin W φ L B) (hj : j ≤ r.k) :
    ContinuousOn (meanJ r j) (Icc (r.logRadius j) (r.logRadius (j+1))) ∧
    ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), HasDerivAt (meanJ r j) (driftJ r j x) x := by
  obtain ⟨⟨a⟩,⟨b⟩,he⟩ := mode_moments r h hj
  exact ⟨a.mean_cont (μ := supply P), fun _ hx => a.mean_deriv b (μ := supply P) he hx⟩

theorem meanJ_arc (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    {A : ℝ} (ha : 0 ≤ A)
    (bound : ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), |driftJ r j x| ≤ A) :
    |meanJ r j (r.logRadius (j+1)) - meanJ r j (r.logRadius j)| ≤ A := by
  rcases (r.ordered _ hj).eq_or_lt with he|hl
  · rw [he,sub_self,abs_zero]
    exact ha
  obtain ⟨hc,hd⟩ := meanJ_deriv r h hj
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (meanJ r j) (driftJ r j) hl hc hd
  have hu := bound x (Ioo_subset_Icc_self hx)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hl),div_le_iff₀ (sub_pos.mpr hl)] at hu
  exact hu.trans (mul_le_of_le_one_right ha (Scan.duration r hj))

end Critical.Shield.Alarm.OffBall.Source.Mark
