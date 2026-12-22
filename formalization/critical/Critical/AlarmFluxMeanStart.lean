import Critical.AlarmFluxMeanNearby
import Critical.AlarmFluxMicroscopic
import Critical.JointScanCenteredPrice

/-! The initial marked constant mode converges to one by the actual
Gaussian variance bound and the clipping estimate. -/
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


theorem subtract_one {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
    (h : HeatBudget.Controlled V) : HeatBudget.Controlled (fun z => V z - 1) := by
  obtain ⟨A,hA,hb⟩ := h.bound
  refine ⟨fun g => (h.meas g).sub measurable_const,⟨A+1,by positivity,?_⟩,?_⟩
  · intro z g
    rw [add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb z g) le_rfl)
  · intro z f g
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_left,
      inner_sub_right,h.symm]

def initialJ (v : Visit (law P : Measure (Space Ω)) scope) :=
  meanJ (full v) 0 (Boot.start v)

theorem initialJ_shift (ho : v.p.Origin W φ L B) :
    initialJ v - 1 = ∫ z,
      (⟪unitVector,(J (full v) 0 (Boot.start v) z - 1) unitVector⟫_ℂ).re ∂supply P := by
  obtain ⟨⟨a⟩,_,_⟩ := mode_moments (full v) ho (Nat.zero_le _)
  have he : Flux.pair unitVector unitVector 1 = 1 := by
    rw [Flux.pair_apply,ContinuousLinearMap.one_apply,← real_pair,real_inner_self_eq_norm_sq,
      show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal _).norm_eq_one _,one_pow]
  change _ = ∫ z, Flux.pair unitVector unitVector (J (full v) 0 (Boot.start v) z - 1) ∂supply P
  simp_rw [map_sub,he]
  rw [integral_sub (a.int (Boot.start_region v)) (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul]
  rfl

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {A : ℝ}

theorem initialJ_limit (h : m.Profiles) (hmv : MovingProbes m)
    (hlen : Tendsto (length v) atTop atTop) (hA : 0 ≤ A) (hb : 0 < B)
    (hs : Boot.Size W φ L B A v) :
    Tendsto (fun n => initialJ (v n)) atTop (𝓝 1) := by
  obtain ⟨_,_,N₁,_,_,htape⟩ := Mark.defect_tape (L := L) (B := B) W φ m h
  obtain ⟨D,N₂,hD,hM⟩ := Mark.defect_moments (L := L) W φ m hA hb
  obtain ⟨C,_,hc⟩ := mode_error
  have hh := (billJ_small.comp hlen).const_mul (C*D)
  rw [mul_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hlen.eventually_ge_atTop N₁,hlen.eventually_ge_atTop N₂,
    hlen.eventually_ge_atTop 1,hs] with n hn₁ hn₂ hn₃ hn
  obtain ⟨c,ho,hs,hm⟩ := hn
  obtain ⟨F,hF,_,he⟩ := htape ho.origin hn₁
  have hvar := hM ho hn₂ hs hm F hF he
  let x := Boot.start (v n)
  let V := fun z => J (full (v n)) 0 x z - 1
  have he' : (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z)) =
      F ∘ m.data W φ (v n).p.i (v n).p.r 0 := he
  have hh₀ : Moments (supply P) id (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z))
      (Real.exp x) (length v n) D (1/Real.sqrt (length v n)) := by
    rw [he']
    exact hvar
  rw [Real.norm_eq_abs,initialJ_shift ho.origin]
  exact hc (Real.exp_pos _) hn₃ hD (by positivity : 0 ≤ 1/Real.sqrt (length v n))
    (Force.eighth x) V
    (subtract_one (controlJ _ ho.origin hmv (Nat.zero_le _) (Boot.start_region (v n))).1) hh₀

end Critical.Shield.Alarm.OffBall.Source.Mark
