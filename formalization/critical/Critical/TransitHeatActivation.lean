import Critical.TransitHeatLedger
import Critical.OriginMaskBill

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatActivationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem release_sensor {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {E : Set Z}
    (he : MeasurableSet E) {f : Z → ℝ} (hz : ∀ z ∉ E, f z = 0)
    {D : ℝ} {G : Z → ℝ} (hn : ∀ z, 0 ≤ G z) (hg : Cost (μ.restrict E) G D)
    (hb : ∀ᵐ z ∂(μ.restrict E), |f z|^2 ≤ G z) :
    ∃ H : Z → ℝ, (∀ z, 0 ≤ H z) ∧ Cost μ H D ∧ ∀ᵐ z ∂μ, |f z|^2 ≤ H z := by
  refine ⟨E.indicator G,indicator_nonneg (fun z _ => hn z),⟨?_,?_⟩,?_⟩
  · exact (integrable_indicator_iff he).mpr hg.1
  · rw [integral_indicator he]
    exact hg.2
  filter_upwards [(ae_restrict_iff' he).mp hb] with z h
  by_cases hu : z ∈ E
  · rw [indicator_of_mem hu]
    exact h hu
  simp [hu,hz z hu]

theorem wholePrice_increase {v : Input} {D M N η P R : ℝ} {d : ℕ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hp : 0 ≤ P) (hr : P ≤ R) :
    wholePrice v A D M N η P d ≤ wholePrice v A D M N η R d := by
  unfold wholePrice
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp hr (by norm_num)) hd) (by positivity)

theorem wholePrice_nonneg {v : Input} {D M N η P : ℝ} {d : ℕ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hm : 0 ≤ M) (hn : 0 ≤ N) (hp : 0 ≤ P) :
    0 ≤ wholePrice v A D M N η P d := by
  unfold wholePrice
  positivity

theorem mask_support (h : s.Room w) {R : ℝ} (he : h.Activation (j+1) R)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ ν₀)
    (c : UnitTorus) :
    ∃ E, MeasurableSet E ∧ (μ.restrict E).real univ ≤ R ∧
      ∀ z ∉ E, ∀ v U, h.maskRate j z v U c = 0 := by
  let i := (s.grid.tiles j).label c
  refine ⟨h.alarmCell j i,m.readMask_meas W φ h.data.i s.grid B h.data.c
    h.data.kinetic h.symbol s.rolling_good.2.1.1 j i,?_,
    fun z hz v U => h.silent j z v U i hz c rfl⟩
  rw [Measure.real_def,Measure.restrict_apply_univ]
  refine (ENNReal.toReal_mono (measure_ne_top (ν₀) _) (hμ _)).trans ?_
  rw [← Measure.real_def,alarmCell,m.readMask_real]
  exact he j (Nat.lt_succ_self j) i

end Room


end Gauge
end Critical.Shield.Method.Vary
