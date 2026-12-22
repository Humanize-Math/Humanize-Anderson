import Critical.AnnulusFreeShiftInverse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCplMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Shot

open Tangent.Match
open Lifts (MatrixData)

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (p : s.Shot y) (h : s.Room w)
local notation "Bloc" => Tangent.Match.Velocity MatrixData

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem moved_eval (ν : Measure ((ℕ → Ω) × (ℕ → Ω))) {a : (ℕ → Ω) × (ℕ → Ω) → ℕ → Ω}
    (ha : MeasurePreserving a ν (ν₀)) {F : (ℕ → Ω) → UnitTorusOperator}
    (hi : Integrable F (ν₀)) (f : UnitTorusL2) :
    (∫ z, F z ∂ν₀) f = ∫ z, F (a z) f ∂ν := by
  have hb : Integrable (fun z => F (a z)) ν := (ha.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← ContinuousLinearMap.integral_apply hb f,
    ← integral_map ha.measurable.aemeasurable
      (show AEStronglyMeasurable F (ν.map a) by rw [ha.map_eq];exact hi.aestronglyMeasurable),
    ha.map_eq]

theorem expected_shift (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hm : MovingProbes m)
    (σ : ℝ) (X : Bloc) (x : UnitTorus) (f : UnitTorusL2) :
    p.expected h σ X (torusTranslationIsometry x f) =
      torusTranslationIsometry x (p.expected h σ X f) := by
  let v := forward σ w.2.1.2.1 X
  let k := s.grid.firstFace y
  let F := (h.safe k).indicator (fun z => p.forwardMap h σ z X)
  let T := (torusTranslationIsometry x).toContinuousLinearEquiv.toContinuousLinearMap
  have hi : Integrable F (ν₀) := (integrable_indicator_iff (h.safe_meas p.bound)).mpr
    (p.finite_forward h hw σ X)
  obtain ⟨ν,h₁,h₂,hν⟩ := h.coupled_move hw hm v p.bound x
  have hv : Integrable (fun z => F z.1 f) ν :=
    ((ContinuousLinearMap.apply ℂ UnitTorusL2 f).integrable_comp ((h₁.integrable_comp hi.aestronglyMeasurable).mpr hi))
  have he : p.expected h σ X = ∫ z, F z ∂ν₀ :=
    (integral_indicator (h.safe_meas p.bound)).symm
  rw [he,moved_eval ν h₂ hi (torusTranslationIsometry x f),moved_eval ν h₁ hi f]
  change _ = T (∫ z, F z.1 f ∂ν)
  rw [← T.integral_comp_comm hv]
  apply integral_congr_ae
  filter_upwards [hν] with z hz
  have hs := hz.1.safe hm k
  by_cases hu : z.1 ∈ h.safe k
  · unfold F
    rw [indicator_of_mem hu,indicator_of_mem (hs.mpr hu)]
    exact sandwich_move (h.contact p.bound p.arc) z.1 z.2 v.2.1 x
      (hz.1.inverse hm p.bound p.arc) (hz.2 hu) f
  simp only [F,indicator_of_not_mem hu,indicator_of_not_mem (mt hs.mp hu),
    ContinuousLinearMap.zero_apply,map_zero]

end Shot
end Gauge
end Critical.Shield.Method.Vary
