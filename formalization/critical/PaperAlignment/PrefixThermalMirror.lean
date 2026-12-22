import PaperAlignment.PrefixThermalTensor
import PaperAlignment.PrefixMirrorLaw

/-! Reflection in all four axes preserves the law of the smoothed kernel for any positive heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance thinEven1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

attribute [local instance] Critical.fourier_separable

open Force

theorem initial_tensor_even_σ (h : v.p.Origin W φ L B) (z : Ends (Fin n)) :
    tensor_σ (supply P) ((full v).field 0 (start v)) (start v) (Neg.neg ∘ z) =
    tensor_σ (supply P) ((full v).field 0 (start v)) (start v) z := by
  obtain ⟨c,hc⟩ := h.born
  let i := v.p.i
  let W₀ := Seed.copy W 0
  let K := Mass.green v.p.a (radiusTime (start v))
  have hk : torusReflectOperator K = K := by
    obtain ⟨G,hG,_,ha⟩ := h.reference 0
    unfold K
    rw [ha]
    exact reflect_green hG _
  let Y := Resampling.field φ W₀ i
  have he : (full v).field 0 (start v) = seedOperator i B c K ∘ Y := by
    rw [← track_field (full v) h (Nat.zero_le _) (start_region v)]
    funext u
    unfold courseField Trajectory.FirstContact.arcPotential
    rw [(multiplier hc u).2,neg_neg]
    rfl
  let X (j : Fin n) (u : FieldSample) := physicalHeatSmoothedKernel (short_time (start v))
    (seedOperator i B c K u) (z (j,false),z (j,true))
  have hx (j) : Measurable (X j) :=
    measurable_kernelPair (seed_measurable i B c K) _ _
  let ν := (supply P).map Y
  have hy : MeasurePreserving Y (supply P) ν := ⟨Resampling.field_measurable φ W₀ i,rfl⟩
  have hm : MeasurePreserving mirrorInput ν ν := by
    unfold ν Y supply
    rw [Resampling.field_law]
    exact φ.measurePreserving_sample_reflect W₀ i.positive
  have hh : uvOrderedCumulant (supply P) (fun j => X j ∘ (mirrorInput ∘ Y)) =
      uvOrderedCumulant (supply P) (fun j => X j ∘ Y) := by
    rw [uvOrderedCumulant_comp_measurePreserving (hm.comp hy) _ hx,
      uvOrderedCumulant_comp_measurePreserving hy _ hx]
  simp only [Function.comp_def,X,mirror_kernel i B c K hk] at hh
  rw [he]
  exact hh

end Critical.Shield.Alarm.OffBall.Source.Boot
