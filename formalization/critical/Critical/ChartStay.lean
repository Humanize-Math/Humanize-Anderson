import Critical.RecordContour
import Critical.RecordChart

/-!
# First contact at the actual upper vertex of a chart

The terminal vertex is the original physical operator. Internal vertices
use the matrix, mass and cutoff at the matching recorded point.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology FirstContact
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

def ResidualStays : Prop :=
  ∀ f : UnitTorusL2, RealProbe f → ∃ C : ℝ, 0 < C ∧
    ∀ δ > 0, ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (q.plan i).Safe (q.plan i).base → ∀ a,
      (¬ Alive (q.model φ W) i a i.last →
        InitialResidual φ W i (parameter (q.model φ W) i a) f δ) ∧
      ∀ l, j ≤ l → l < i.last → Alive (q.model φ W) i a (l+1) →
        ¬ Through (q.model φ W) φ W C i a l →
        let c := parameter (q.model φ W) i a
        if l+1 = i.last then InitialResidual φ W i c f δ
        else RecordResidual (q.point (l+1) (q.record i c (l+1))) φ W f δ

variable {q φ W u}
theorem ResidualStays.physical (h : q.ResidualStays φ W u) :
    PhysicalStays (q.model φ W) φ W u := by
  intro f hf
  obtain ⟨C,hC,hj⟩ := h f hf
  refine ⟨C,hC,fun δ hδ => ?_⟩
  filter_upwards [hj δ hδ] with j hj'
  filter_upwards [hj'] with i hi
  intro hs a
  obtain ⟨h₀,h₁⟩ := hi hs a
  refine ⟨h₀,?_⟩
  intro l hjl hl ha ht
  have hr := h₁ l hjl hl ha ht
  let c := parameter (q.model φ W) i a
  rw [lawAt,lawHomeo.apply_symm_apply]
  by_cases he : l+1 = i.last
  · have hn : ¬ l+1 < (q.model φ W).last i := not_lt.mpr he.ge
    rw [if_neg hn]
    have hx : InitialResidual φ W i c f δ := (if_pos he).mp hr
    exact ⟨Ω,inferInstance,P,inverse φ W i c,
      (kernel_measurable φ W i c).aemeasurable,rfl,hx.exit⟩
  · have hk : l+1 < (q.model φ W).last i := lt_of_le_of_ne (Nat.succ_le_of_lt hl) he
    rw [if_pos hk]
    have hx : RecordResidual (q.point (l+1) (q.record i c (l+1))) φ W f δ :=
      (if_neg he).mp hr
    exact hx.sampled

end Critical.Trajectory.Chart
