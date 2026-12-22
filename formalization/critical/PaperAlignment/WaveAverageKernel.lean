import PaperAlignment.WaveAverageBound

/-! Wave moments as consequences of the two kernel mass estimates.
Weights may dominate the endpoint distance by *any* choice of diameter. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact.Contact
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {V : Ω → Edge → ℂ} {n : ℕ}
local notation "μ" => (Q : Measure Ω)

variable {R η B C : ℝ} {Y : Ω → ℝ} {Z : WaveIndex n → Ω → ℝ} {u : WaveIndex n → ℝ}

theorem PairCost.of_weight (D : Two → ℝ) (hD : ∀ p, dist p.1.1 p.2.1 ≤ D p)
    (hR : 0 < R)
    (hi : Integrable (fun p => (1 + D p/R)^4 * ‖cov Q V p‖) ρ₂)
    (hb : (∫ p, (1 + D p/R)^4 * ‖cov Q V p‖ ∂ρ₂) ≤ B) :
    PairCost Q V R B := by
  have hd (p : Two) : 0 ≤ D p / R := div_nonneg (dist_nonneg.trans (hD p)) hR.le
  refine ⟨fun p => (1 + D p/R)^4,fun p => one_le_pow₀ (by linarith [hd p]),?_,hi,hb⟩
  intro p
  have ha := hd p
  have hw : D p/R ≤ (1 + D p/R)^2 := by nlinarith
  have hh := pow_le_pow_left₀ ha hw 2
  rw [div_pow,← pow_mul] at hh
  exact (pow_le_pow_left₀ dist_nonneg (hD p) 2).trans
    ((div_le_iff₀' (by positivity : 0 < R^2)).mp hh)

theorem Field.waveMoments (h : Field Q V) (hB : PairCost Q V R B)
    (hC : connectedPrice Q V ≤ C) (hZ : ∀ k, Represents νₑ V (Z k) (legTest k (u k)))
    (hY : Represents νₑ V Y (fun _ => 1))
    (hu : ∀ k, |u k| ≤ 2) (he : ∀ k, |(u k)^2-1| ≤ η) :
    WaveMoments μ Z (∫ ω, Y ω ^ 2 ∂μ) ((∫ ω, Y ω ^ 2 ∂μ) + loss n R η * B)
      (C * 4^4) (loss n R η * B) := by
  have hb (k) := h.bias hB (hZ k) hY (hu k) (he k)
  exact {
    fourth := fun k => h.four (hZ k) (leg_cont _ _).measurable (leg_price k (hu k)) (by norm_num)
    centered := fun k => h.zero (hZ k) (leg_cont _ _).measurable (leg_price k (hu k))
    orthogonal := fun k l => orthogonal h.stationary h.regular (hZ k) (hZ l) (hu k) (hu l)
    second := fun k => by linarith [(le_abs_self _).trans (hb k)]
    cumulant := fun k l => (le_abs_self _).trans (h.cumulant hC (hZ k) (hZ l) (hu k) (hu l))
    bias := hb
  }

theorem moments_scaled {b A E D A' E' D' : ℝ} (h : WaveMoments μ Z b A E D)
    (hA : A ≤ A' / (n:ℝ)) (hE : E ≤ E' / (n:ℝ)^6) (hD : D ≤ D' / (n:ℝ)^3) :
    ScaledMoments μ Z b A' E' D' :=
  ⟨h.fourth,h.centered,h.orthogonal,fun k => (h.second k).trans hA,
   fun k l => (h.cumulant k l).trans hE,fun k => (h.bias k).trans hD⟩

end Kernel
end Critical.Waves
end
