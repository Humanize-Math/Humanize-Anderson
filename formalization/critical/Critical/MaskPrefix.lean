import Critical.SeedPrefix
import Critical.MaskSites

/-! A single method, with constants independent of the cutoff and all
the record indices, generates the two sequences of insertions. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology FirstContact Shield Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) {β : ℝ}

structure TrialTests (B : ℝ) (s : Seed.Plan β) (m : Method s.setup) : Prop where
  terminal : ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      Trials W φ s m (q.L+1) B (scale i.last) i
        (parameter (q.model φ (Seed.copy W 0)) i b)
        (i.y/i.length - 1) (G := 1) (by intro j k; rw [sub_self,abs_zero]; norm_num)
  recorded : ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R → ∀ k ∈ Finset.Ico j i.last,
      let x := parameter (q.model φ (Seed.copy W 0)) i b
      let p := q.point k (q.record i x k)
      q.valid i x k →
        Trials W φ s m (q.L+1) B (scale k) p.i p.c
          (p.i.y*Real.sqrt p.G.det/scale k - 1) (matrixCube_of_upper p.symm p.cube)

variable {q φ W u} {B : ℝ} {s : Seed.Plan β} {m : Method s.setup}

theorem TrialTests.cells (h : q.TrialTests φ W u B s m) :
    q.CellTests φ (Seed.copy W 0) u B s := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (fits s.setup m.width.B)
  constructor
  · intro R hR
    filter_upwards [h.terminal R hR,Seed.limit T] with i hi hl
    intro b hb
    exact (hi b hb).tested (ht _ hl.1 i hl.2.1)
  · intro R hR
    filter_upwards [h.recorded R hR,Seed.record_limit T] with j hj ht'
    filter_upwards [hj,ht'] with i hi hti
    intro b hb k hk x hv
    let p := q.point k (q.record i x k)
    exact (hi b hb k hk hv).tested (ht _ (hti k hk) p.i p.size.length.ge)

end Critical.Trajectory.Chart
