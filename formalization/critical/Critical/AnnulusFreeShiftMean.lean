import Critical.AnnulusFreeBasisMove
import Critical.AnnulusFreeShiftInverse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance responseMoveMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

open Tangent.FreeSum
local notation "Op" => UnitTorusOperator
variable {x : UnitTorus} {z z' : ℕ → Ω}

variable (h : s.Room w)

def FrozenMatch : Prop :=
  (∀ i < s.grid.k, ∀ b, h.layer i b = h.frozenLayer i b) ∧
  ∀ i ≤ s.grid.k, ∀ b v, h.frozenJet v s.surface i b = h.jet v s.surface i b

theorem affine_move (π : Coupling W (shiftNoise x)) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hm : MovingProbes m) (hj : j ≤ s.grid.k) (hc : h.FrozenMatch) :
    ∀ᵐ z ∂π.law, ∀ v, ∀ f : UnitTorusL2,
      h.tangentJet j z.2 v (torusTranslationIsometry x f) =
        torusTranslationIsometry x (h.tangentJet j z.1 v f) := by
  refine h.frozen_transport π hw hm hj ?_ (hc.2 _ hj)
  intro z z' hz i hi
  rw [← hc.1 i (hi.trans_le hj),← hc.1 i (hi.trans_le hj)]
  exact hz.transports hm i

theorem moved_average (π : Coupling W (shiftNoise x)) {Y : (ℕ → Ω) → Op}
    (hy : ∀ᵐ z ∂π.law, ∀ f : UnitTorusL2, Y z.2 (torusTranslationIsometry x f) =
      torusTranslationIsometry x (Y z.1 f)) (f : UnitTorusL2) :
    (∫ z, Y z ∂ν₀) (torusTranslationIsometry x f) =
      torusTranslationIsometry x ((∫ z, Y z ∂ν₀) f) := by
  by_cases hi : Integrable Y (ν₀)
  · have hh {a : (ℕ → Ω) × (ℕ → Ω) → ℕ → Ω} (ha : MeasurePreserving a π.law (ν₀))
        (f : UnitTorusL2) :
        (∫ z, Y z ∂ν₀) f = ∫ z, Y (a z) f ∂π.law := by
      have hb : Integrable (fun z => Y (a z)) π.law :=
        (ha.integrable_comp hi.aestronglyMeasurable).mpr hi
      rw [← ContinuousLinearMap.integral_apply hb f,← integral_map ha.measurable.aemeasurable
        (show AEStronglyMeasurable Y (π.law.map a) by rw [ha.map_eq];exact hi.aestronglyMeasurable),
        ha.map_eq]
    rw [hh π.right,hh π.left f]
    exact (integral_congr_ae (hy.mono fun _ hz => hz f)).trans
      ((torusTranslationIsometry x).toLinearIsometry.integral_comp_comm _)
  rw [integral_undef hi,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,map_zero]

end Room
end Gauge
end Critical.Shield.Method.Vary
