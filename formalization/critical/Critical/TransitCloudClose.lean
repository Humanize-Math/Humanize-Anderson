import Critical.TransitCloudOpen
import Critical.MeterInitialCost

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance transitCloudCloseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000


namespace Cloud
open scoped ENNReal
open Set
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem vanish {f : ℕ → Y → ℝ}
    (hi : ∀ n, Integrable (fun z => f n z^2) μ)
    (hb : ∀ n, (∫ z, f n z^2 ∂μ) ≤ (1/2:ℝ)^n) :
    ∀ᵐ z ∂μ, Tendsto (fun n => |f n z|) atTop (𝓝 0) := by
  let F (n : ℕ) (z : Y) := ENNReal.ofReal (f n z^2)
  have mf (n) : AEMeasurable (F n) μ := (hi n).aemeasurable.ennreal_ofReal
  have hf (n) : (∫⁻ z, F n z ∂μ) ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have ht : (∫⁻ z, ∑' n, F n z ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum mf]
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hf).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum mf) ht] with z hz
  have hs : Summable (fun n => f n z^2) := by
    simpa only [F, ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal (f := fun n => F n z) hz.ne
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.tendsto_atTop_zero.sqrt

private theorem from_eventual {s : ℕ → Set Y} {u : Set Y} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ᵐ z ∂μ, z ∈ u → ∀ᶠ n in atTop, z ∈ s n)
    (hc : ∀ n, μ.real (s n) ≤ B) : μ.real u ≤ B := by
  let t (j : ℕ) := {z | ∀ n ≥ j, z ∈ s n}
  have ht : Monotone t := fun _ _ he _ hz n hn => hz n (he.trans hn)
  have he : u ≤ᵐ[μ] ⋃ i, t i :=
    h.mono fun _ hz h₀ => Set.mem_iUnion.mpr (eventually_atTop.mp (hz h₀))
  have hs : μ u ≤ ENNReal.ofReal B := by
    refine (measure_mono_ae he).trans ?_
    rw [ht.measure_iUnion]
    refine iSup_le fun i => (measure_mono (show t i ⊆ s i from fun _ hz => hz i le_rfl)).trans ?_
    simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      ENNReal.ofReal_le_ofReal (hc i)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hb)

/-- An open failure event keeps its probability bound at a limiting parameter,
even when continuity of the underlying field is known only in mean square. -/
theorem frequent {E : Type*} [PseudoMetricSpace E] {G : E → Prop} {x : E}
    {B C : ℝ} (hb : 0 ≤ B) {u : Set Y} (h : ∃ᶠ y in 𝓝 x, G y)
    (t : ∀ y, G y → Set Y) (F : ∀ y, G y → Y → ℝ)
    (hh : ∀ y, ∀ hy : G y, Integrable (fun z => F y hy z^2) μ ∧
        (∫ z, F y hy z^2 ∂μ) ≤ C*dist y x^2)
    (he : ∀ y, ∀ hy : G y, μ.real (t y hy) ≤ B)
    (hc : ∀ y : ℕ → E, ∀ hy : ∀ n, G (y n), ∀ z ∈ u,
      Tendsto (fun n => |F (y n) (hy n) z|) atTop (𝓝 0) →
      ∀ᶠ n in atTop, z ∈ t (y n) (hy n)) : μ.real u ≤ B := by
  have h₀ : Tendsto (fun y => C*dist y x^2) (𝓝 x) (𝓝 0) := by
    have hcont : Continuous (fun y => C*dist y x^2) := by fun_prop
    simpa using hcont.tendsto x
  choose y hy hf using fun n : ℕ => (h.and_eventually (h₀.eventually
    (ge_mem_nhds (show (0:ℝ) < (1/2:ℝ)^n by positivity)))).exists
  have ht := vanish (f := fun n => F (y n) (hy n))
    (fun n => (hh _ _).1) (fun n => (hh _ _).2.trans (hf n))
  exact from_eventual hb (ht.mono fun z hz hu => hc y hy z hu hz) (fun n => he (y n) (hy n))

end Cloud
end Critical.Shield.Method
