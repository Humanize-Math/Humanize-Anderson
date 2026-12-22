import PaperAlignment.PowerMicroNorm
import Critical.AnnulusFrozenSlices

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
def noiseDiff (φ : UnitTorusMollifier) (k : ℕ) (u : ℝ) (zx : Pair × UnitTorus) : ℂ :=
  φ.sample (Seed.copy W k) u zx.1.1 zx.2 - φ.sample (Seed.copy W k) u zx.1.2 zx.2

theorem noiseDiff_meas (φ : UnitTorusMollifier) (k : ℕ) (u : ℝ) :
    Measurable (noiseDiff W φ k u) := by
  have he : Continuous (fun q : C(UnitTorus, ℂ) × UnitTorus => q.1 q.2) := continuous_eval
  have hm := φ.measurable_sample (Seed.copy W k) u
  exact (he.measurable.comp ((hm.comp measurable_fst.fst).prodMk measurable_snd)).sub
    (he.measurable.comp ((hm.comp measurable_fst.snd).prodMk measurable_snd))

theorem noiseDiff_ae (φ : UnitTorusMollifier) (k : ℕ) (hε : 0 < ε) (x y : UnitTorus) :
    ∀ᵐ z ∂insideRefresh W y ρ, ‖noiseDiff W φ k ε (z,x)‖ =
    ‖(Seed.copy W k).evaluate (φ.test hε x) z.1 - (Seed.copy W k).evaluate (φ.test hε x) z.2‖ := by
  have ht := φ.sample_ae (Seed.copy W k) hε x
  have hr := (rawInfo W (Metric.closedBall y ρ)ᶜ).le
  filter_upwards [(Twin.first ν₀ hr).quasiMeasurePreserving.ae ht,
    (Twin.second ν₀ hr).quasiMeasurePreserving.ae ht] with z h₁ h₂
  unfold noiseDiff
  rw [h₁,h₂,← Complex.ofReal_sub,Complex.norm_real]
  rfl

theorem noiseDiff_cost (φ : UnitTorusMollifier) (k : ℕ) (hε : 0 < ε) (hlim : ε ≤ 1) (x y : UnitTorus)
    (hρ : 0 < ρ) (hn : 0 < n) :
    Bound (insideRefresh W y ρ) (2*n) (fun z => noiseDiff W φ k ε (z,x))
      (2*Real.sqrt (2*n) * ((4*ρ)^2 * (mollifierCap φ / ε^4))) := by
  have hb := cut_bound W k (φ.test hε x)
    (show MeasurableSet (Metric.closedBall y ρ) from Metric.isClosed_closedBall.measurableSet) hn
  have he := cut_norm (φ.test hε x) (div_nonneg (mollifierCap_nn φ) (by positivity)) (test_cap φ hε hlim x) y hρ
  have hu := hb.mono (mul_le_mul_of_nonneg_left he (by positivity))
  exact hu.major ((noiseDiff_meas W φ k ε).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((noiseDiff_ae W φ k hε x y).mono fun _ hz => hz.le)

theorem noiseDiff_zero (φ : UnitTorusMollifier) (k : ℕ) (hε : 0 < ε) (x y : UnitTorus)
    (he : ε*φ.radius + ρ < dist x y) :
    ∀ᵐ z ∂insideRefresh W y ρ, ‖noiseDiff W φ k ε (z,x)‖ = 0 := by
  have hh := φ.test_zero_outside_enlargedBall hε x 0 (Metric.mem_closedBall_self (x:=x) le_rfl)
  rw [zero_add] at hh
  have hs : ∀ᵐ u ∂(volume : Measure UnitTorus), u ∉ (Metric.closedBall y ρ)ᶜ → φ.test hε x u = 0 := by
    filter_upwards [hh] with u hu hf
    apply hu
    intro ht
    have hl := Metric.mem_closedBall.mp (show u ∈ Metric.closedBall y ρ by simpa using hf)
    have h₀ := Metric.mem_closedBall.mp ht
    rw [dist_comm] at h₀
    exact (not_le.mpr he) ((dist_triangle x u y).trans (add_le_add h₀ hl))
  have hr := (rawInfo W (Metric.closedBall y ρ)ᶜ).le
  filter_upwards [noiseDiff_ae W φ k hε x y (ρ:=ρ),
    Twin.same ν₀ hr (raw_test_measurable W k hs)] with z hz ht
  rw [hz,ht,sub_self,norm_zero]

end Critical.Shield.Method.Vary.Gauge.Board.Micro
end
