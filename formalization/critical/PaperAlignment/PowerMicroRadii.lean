import PaperAlignment.PowerMicroFlagged
import PaperAlignment.PowerMicroCard
import Critical.SpatialTotalScarcity

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem T_clusters_radii (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (Q D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ H ≥ (0:ℝ), ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (supply P).real E ≤ Real.exp (-Q*A) ∧
          ∀ z ∉ E, ∀ y : UnitTorus, ((activeRadii W (s.sample x) D z y).card:ℝ) ≤ H := by
  filter_upwards [T_clusters_flagged W φ β hβ hu Q (4+2*D) (by positivity)] with B hb
  obtain ⟨q,m,hg,hc⟩ := hb
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (24:ℝ)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  refine ⟨q,m,hg,?_⟩
  filter_upwards [hc] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨H,hH,ho⟩ := hj
  refine ⟨(1+H)*K,by positivity,?_⟩
  filter_upwards [ho] with A ha s x hx ht
  have hc' := ha s x hx ht
  have he : s.grid.k = (s.sample x).r.k := (s.mesh_indices x).1
  rw [he] at hc'
  exact few_to_radii (a:=s.sample x) (A:=A) (W:=W) hD hK s.pos.le rfl hc'
end Critical.Shield.Method.Vary.Gauge.Room
end
