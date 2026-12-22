import PaperAlignment.PrefixSmallAll
import PaperAlignment.PowerSmallMask

/-! The two events of T:small for one common stopped trajectory. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room

open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixRatioPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Tangent.Even Tangent.Even.Pieces Alarm.OffBall.Source

theorem T_small_prefix (σ₀ : ℝ) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32)
    (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body) (Y : ℝ),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P Y R →
        ∃ h : s.Room (-A,x,0),
        (∀ j < s.grid.k, s.grid.logPoint (j+1) ≤ Y → ∀ (i : Fin (s.grid.tiles j).n) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.sqrt (s.grid.t (j+1))/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space {z | ∃ u,
            (s.grid.tiles j).label u = i ∧ (h.mask j z u ≠ 0 ∨ ∃ v D, h.maskRate j z v D u ≠ 0)} A N Q) ∧
        ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
          t ≤ -β*A → t ≤ Y →
          ∀ (p : UnitTorus × UnitTorus) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.exp t/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space
            {z | A^(-1/8:ℝ) < Real.exp t^6 * ‖physicalHeatSmoothedKernel
              (show 0 < Real.exp t^2*σ₀ by positivity) ((h.contact hj ht).field z) p‖} A N Q := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  filter_upwards [T_small_all_prefix W φ β hβ hu N Q] with B hb
  obtain ⟨q,m,hg,hr⟩ := hb
  refine ⟨q,m,hg,?_⟩
  filter_upwards [hr] with R hR
  filter_upwards [hR] with J hJ
  filter_upwards [hJ] with A hA s x Y hx hf
  obtain ⟨h,hh,hk⟩ := hA s x Y hx hf
  refine ⟨h,?_,?_⟩
  · intro j hj hy i y U hU
    rw [← mask_union W φ h j i]
    exact hh j hj hy i y U hU
  intro j t hj ht hp hy p y U hU
  have he : (h.contact hj ht).S * heatRatio = Real.exp t^2*σ₀ := by
    exact congrArg (fun r : ℝ => r*σ₀) (h.true_arc_time hj ht)
  have he' (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) {b : ℝ} (hb : 0 < b)
      (hs : a.S * heatRatio = b) :
      entrySizeRatio a p (Real.exp t) z = Real.exp t^6 * ‖physicalHeatSmoothedKernel hb (a.field z) p‖ := by
    subst b
    rfl
  have hm := hk hj ht hp hy p y U hU
  simp_rw [fun z => he' _ z (show 0 < Real.exp t^2*σ₀ by positivity) he] at hm
  exact hm

#print axioms T_small_prefix

end Critical.Shield.Method.Vary.Gauge.Room
end
