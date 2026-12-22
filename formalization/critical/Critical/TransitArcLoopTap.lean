import Critical.TangentFlowSpaceMatch
import Critical.TransitArcLoopTiles



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance loopWeightedTapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance loopTapProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal


variable {ι : Type} [Fintype ι]

theorem sum_tap (P : ι → ℂ) (i j : ι → I) (F : ι → Tap → ℂ)
    (h : ∀ a, Represent (E:=Fiber) (F a)) :
    ‖∑ a, P a * F a (tap (i a) (j a))‖ₑ ≤
      ∫⁻ p, ‖∑ a, P a * phase (i a) (j a) p * F a (sample p)‖ₑ ∂ν := by
  refine le_trans (le_of_eq ?_) (enorm_integral_le_lintegral_enorm _)
  have he (a) : Integrable (fun p => P a * phase (i a) (j a) p * F a (sample p)) ν := by
    obtain ⟨f,hf⟩ := h a
    simp only [hf,mul_assoc]
    exact (phase_integrable (i a) (j a) f).const_mul _
  rw [integral_finset_sum _ (fun a _ => he a)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_assoc,integral_const_mul,(h a).read]

variable {U : Tap → Slot Ω} {V : Channels Ω}

theorem line_sum [IsFiniteMeasure μ] (h : Line μ U) (l j : I) (k : ι → I) (P : ι → ℂ) :
    ‖∑ a, P a * Feed.variation μ (bands U) (k a) l j‖ₑ ≤
      ∫⁻ p, ∫⁻ q, ∫⁻ z, ‖∑ a, P a * phase l (k a) p * phase (k a) j q * phase j l z *
        d3 μ (U (sample p)) (U (sample q)) (U (sample z))‖ₑ ∂ν ∂ν ∂ν := by
  refine (sum_tap P (fun _ => l) k
    (fun a x => d3 μ (U x) (U (tap (k a) j)) (U (tap j l)))
    (fun _ => h.mark₃ (h.evaluate _) (h.evaluate _))).trans (lintegral_mono fun p => ?_)
  refine (sum_tap (fun a => P a * phase l (k a) p) k (fun _ => j)
    (fun _ x => d3 μ (U (sample p)) (U x) (U (tap j l))) ?_).trans (lintegral_mono fun q => ?_)
  · intro a
    simp_rw [d3_swap μ (U (sample p))]
    exact h.mark₃ (h.evaluate _) (h.evaluate _)
  refine sum_tap (fun a => P a * phase l (k a) p * phase (k a) j q) (fun _ => j) (fun _ => l)
    (fun _ x => d3 μ (U (sample p)) (U (sample q)) (U x)) ?_
  intro a
  simp_rw [d3_cycle μ (U (sample p)) (U (sample q))]
  exact h.mark₃ (h.evaluate _) (h.evaluate _)

end Warm
end Critical.Tangent.Cubic
