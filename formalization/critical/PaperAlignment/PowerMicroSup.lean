import PaperAlignment.PowerMicroVersion
import PaperAlignment.PowerMicroSlice
import Critical.TransitArcGreenDouble

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Micro
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
open Alarm.OffBall Tangent.Even Tangent.Even.Pieces

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
   {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
   {ε ρ : ℝ} {D : Set UnitTorus} {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local notation "Pair" => (ℕ → Ω) × (ℕ → Ω)
theorem cut_match (φ : UnitTorusMollifier) (hε : 0 < ε) (y : UnitTorus) (k : ℕ)
    (ξ : UnitTorus → (ℕ → Ω) → ℝ)
    (he : ∀ x, ξ x =ᵐ[ν₀] (Seed.copy W k).evaluate (restrictedTest φ hε y ρ x))
    (hc : ∀ z, Continuous (fun x => ξ x z)) :
    ∀ᵐ z ∂insideRefresh W y ρ, ∀ x : UnitTorus, ‖noiseDiff W φ k ε (z,x)‖ = |ξ x z.1 - ξ x z.2| := by
  let g := TopologicalSpace.denseSeq UnitTorus
  have hh (i : ℕ) : ∀ᵐ z ∂insideRefresh W y ρ,
      ‖noiseDiff W φ k ε (z,g i)‖ = |ξ (g i) z.1 - ξ (g i) z.2| := by
    have hr := (rawInfo W (Metric.closedBall y ρ)ᶜ).le
    have hD : MeasurableSet (Metric.closedBall y ρ) := Metric.isClosed_closedBall.measurableSet
    filter_upwards [noiseDiff_ae W φ k hε (g i) y (ρ:=ρ),cut_agree W k (φ.test hε (g i)) hD,
      (Twin.first ν₀ hr).quasiMeasurePreserving.ae (he (g i)),
      (Twin.second ν₀ hr).quasiMeasurePreserving.ae (he (g i))] with z hz ht h₁ h₂
    rw [hz,ht,h₁,h₂,Real.norm_eq_abs]
    rfl
  filter_upwards [ae_all_iff.mpr hh] with z hz
  have h₀ : Continuous (fun x => ‖noiseDiff W φ k ε (z,x)‖) :=
    ((φ.sample (Seed.copy W k) ε z.1).continuous.sub (φ.sample (Seed.copy W k) ε z.2).continuous).norm
  have hx := (TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer h₀
    ((hc z.1).sub (hc z.2)).abs (funext hz)
  exact congrFun hx

theorem noise_sup (φ : UnitTorusMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε ρ u : ℝ}, 0 < ε → ε ≤ 1 → 0 < ρ → 1 ≤ u →
      ∀ (y : UnitTorus) (k : ℕ),
      ∃ E : Set Pair, MeasurableSet E ∧
        (insideRefresh W y ρ).real E ≤ 2*((2/ε)^4 * (1026*Real.exp (-(u^2)))) ∧
        ∀ᵐ z ∂insideRefresh W y ρ, z ∉ E → ∀ x : UnitTorus,
          ‖noiseDiff W φ k ε (z,x)‖ ≤ C/ε^2*(ρ/ε)^2*u := by
  obtain ⟨C,hC,hh⟩ := cut_version_tail W φ
  refine ⟨132*C,by positivity,?_⟩
  intro ε ρ u hε hu hρ hm y k
  obtain ⟨ξ,he,hc,ht⟩ := hh hε hu hρ y k
  let D := {z | ∃ x, 66 * (C/ε^2*(ρ/ε)^2) * u < |ξ x z|}
  let F := toMeasurable ν₀ D
  have hF : MeasurableSet F := measurableSet_toMeasurable _ _
  have hcost : (ν₀).real F ≤ (2/ε)^4 * (1026*Real.exp (-(u^2))) := by
    rw [Measure.real,measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (ht hm)
  refine ⟨Prod.fst ⁻¹' F ∪ Prod.snd ⁻¹' F,(measurable_fst hF).union (measurable_snd hF),?_,?_⟩
  · rw [two_mul]
    exact (Twin.both_exceptions (μ:=ν₀) (rawInfo W (Metric.closedBall y ρ)ᶜ).le hF).trans
      (add_le_add hcost hcost)
  filter_upwards [cut_match W φ hε y k ξ he hc] with z hz hf x
  have h₁ : |ξ x z.1| ≤ 66*(C/ε^2*(ρ/ε)^2)*u :=
    le_of_not_gt fun h => hf (.inl (subset_toMeasurable ν₀ D ⟨x,h⟩))
  have h₂ : |ξ x z.2| ≤ 66*(C/ε^2*(ρ/ε)^2)*u :=
    le_of_not_gt fun h => hf (.inr (subset_toMeasurable ν₀ D ⟨x,h⟩))
  rw [hz]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
