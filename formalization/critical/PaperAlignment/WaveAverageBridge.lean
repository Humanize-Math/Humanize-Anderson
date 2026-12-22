import PaperAlignment.WaveAverageMoments
import PAM4D.TaggedCumulantSplit

/-! Compatibility with the upstream convention for the connected four-slot statistic.
Here the ring may be any algebra of integrable test random variables. -/
noncomputable section
namespace Critical.Waves
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 420000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {S Z : WaveIndex n → Ω → ℝ}
    {b A E D F : ℝ}

theorem fourthPair_eq_fourthCumulant {R : Type*} [CommRing R]
    (eval : Ω → R →+* ℝ) (expect : R →+ ℝ)
    (ht : ∀ X, expect X = ∫ ω, eval ω X ∂μ) (X Y : R) :
    fourthPair μ (fun ω => eval ω X) (fun ω => eval ω Y) =
      PAM4D.fourthCumulant expect X X Y Y := by
  simp only [fourthPair,PAM4D.fourthCumulant,ht,map_mul,sq,mul_assoc]
  ring

end Critical.Waves
end
