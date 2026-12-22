import Critical.PathRecords
import Critical.SeedNear

/-! Uniformity on the full suffix. The genuine last cutoff has the
identity matrix, while the last complete dyadic point is a separate
record. Only the latter needs a terminal estimate here. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)

def LastRecord (u : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ D : ℝ, 0 < D ∧
    ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R →
      let z := q.record i ((q.plan i).base + i.width*b) i.last
      matrixCube z.matrix (D/scale i.last) ∧
        |Record.Box.clock i.last z / scale i.last - 1| ≤ 2*d.s.β/1000

variable {q d} {u : ℝ}

theorem SinglePath.record_range (h : q.SinglePath u) (last : q.LastRecord d u)
    {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      ∀ b : ℝ, |b| ≤ R → ∀ l, j ≤ l → l < i.last →
        q.RecordRange d s i ((q.plan i).base+i.width*b) l D := by
  obtain ⟨C,δ,hC,_,hp⟩ := h.propagate hR
  obtain ⟨A,hA,hf⟩ := last R hR
  let D := max C A
  have hd : 0 < D := hC.trans_le (le_max_left _ _)
  have he : 0 < 10*s.δ/256 := by have := s.pos; positivity
  have hb : 0 < 2*d.s.β/1000 := by have := s.beta; positivity
  refine ⟨D,hd,?_⟩
  filter_upwards [hp,h.defect hR hb,
    scale_tendsto.eventually (eventually_ge_atTop (D/(10*s.δ/256)))] with j hj ht hu
  filter_upwards [hj,ht,hf] with i hi hh hlast
  intro b hbr l hjl hli
  let x := (q.plan i).base + i.width*b
  let z := q.record i x (l+1)
  have hg : matrixCube z.matrix (D/scale (l+1)) ∧
      |Record.Box.clock (l+1) z / scale (l+1)-1| ≤ 2*d.s.β/1000 := by
    rcases (show l+1 ≤ i.last from hli).eq_or_lt with hl|hl
    · unfold z
      rw [hl]
      have h₀ := hlast b hbr
      exact ⟨fun a c => (h₀.1 a c).trans (div_le_div_of_nonneg_right
        (le_max_right _ _) (scale_pos _).le),h₀.2⟩
    · have h₀ := (hi b hbr).matrix_bound hC (Nat.le_succ_of_le hjl) hl
      exact ⟨fun a c => (h₀ a c).trans (div_le_div_of_nonneg_right
        (le_max_left _ _) (scale_pos _).le),hh b hbr _ (Finset.mem_Ico.mpr
          ⟨Nat.le_succ_of_le hjl,hl⟩)⟩
  have hg' : matrixCube z.matrix (D/scale l) := fun a c => (hg.1 a c).trans
    (div_le_div_of_nonneg_left hd.le (scale_pos l) (scale_mono (Nat.le_succ l)))
  have hh : D/scale l ≤ 10*s.δ/256 := by
    rw [div_le_iff₀ (scale_pos l),mul_comm]
    exact (div_le_iff₀ he).mp (hu.trans (scale_mono hjl))
  exact ⟨fun a c => (hg' a c).trans hh,hg',hg.2⟩

end Critical.Trajectory.Chart
