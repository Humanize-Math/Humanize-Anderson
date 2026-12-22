import PaperAlignment.SingleCap
import PaperAlignment.SingleWindow
import Critical.PathGuardRange

/-! Part II, §19. Apply the terminal variance bound on the same recorded
points as the finite factorization of the screened test. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance singleSampledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))


open FirstContact
variable {B J A H : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)
    {rates : Contact.Rates} {tail : TailRange}

theorem sampled_variance (hs : q.SinglePath u)
    (ha : q.Alarms φ W u B s m)
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B)
    (hd : Tilt.Data W φ m q.L B J A rates tail H)
    (h : ∀ U, 0 < U → q.Sampled φ W u s m B U (Half.Domain W φ m q.L B J A)) :
    q.TerminalVariance φ W u d s m B := by
  intro i a x hi hx
  obtain ⟨C,hC,hv⟩ := hd.cap_variance d.s rfl
  refine ⟨C,hC,?_⟩
  let R := |x|+1
  have hr : 0 < R := by unfold R; positivity
  have hub : ∀ᶠ n in atTop, |a n| ≤ R := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  have hl : Tendsto (fun n => (i n).last) atTop atTop :=
    (q.model φ (Seed.copy W 0)).diverges.comp hi
  filter_upwards [ht,hv,hs.guard hr,(h R hr).recorded,q.numerical φ W u d s m hs ha hi hx hl]
    with j h₀ h₁ h₂ h₃ h₄
  filter_upwards [hi.eventually h₂,hi.eventually h₃,h₄,hub,hl.eventually (eventually_gt_atTop j)]
    with n hg he hn hb hy
  intro hgen
  let p := q.Mark (i n) (a n) j
  have hg' := (hg _ hb j le_rfl hy.le).2
  rw [matrixAt,if_pos hy] at hg'
  have hk : j ∈ Finset.Ico j (i n).last := Finset.mem_Ico.mpr ⟨le_rfl,hy⟩
  have hr' := he _ hb j hk hgen
  have hp := h₀ p
  let b := hp.layers.1
  obtain ⟨r⟩ := b.grid_exists
  have hh : Half.Domain W φ m q.L B J A (Tilt.course W φ m p r b p.c) := by
    unfold Tilt.course
    rw [p.size.length]
    exact hr' b.good.2.1.1 r
  have hx' : Trajectory.Body.G (Trajectory.Body.state j (q.testPoint (i n) (a n) j)) = p.G :=
    Trajectory.Body.state_matrix _ _
  exact ⟨r,b.good.2.1.1,h₁ p r b hp.range.grid.fits
    (principal_of_valid d s p (hn hgen).1) hx' hg' hh⟩

end Critical.Trajectory.Chart
