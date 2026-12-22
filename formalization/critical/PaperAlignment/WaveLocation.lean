import PaperAlignment.WaveAverageTtest
import PaperAlignment.SingleRecordBound
import Critical.TransitSeedTimes

/-! Place the identity correction on the same recorded screen, at twice
the original logarithmic cap time. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} {q : Plan β} (m : Method q.setup)


theorem wave_face (hu : β ≤ 1/100000000) (hn : 0 < N)
    (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i) :
    ∃ w : SectionAt r, w.s = 2*β*N ∧ w.k = r.firstFace (-(2*β)*N) := by
  have he : r.t 0 ≤ Real.exp (-N)^2 := by
    refine r.start.trans_le ((micro_top h.hl h.hb le_rfl hn.le h.low).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hl : r.logPoint 0 ≤ -N := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    have ht := Real.log_le_log (Real.sqrt_pos.mpr (r.pos 0)) (Real.sqrt_le_sqrt he)
    rwa [Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at ht
  have hh : r.logPoint r.k = -β*N := by
    rw [Mesh.logPoint,min_self,r.stop,show -2*β*N = -β*N + -β*N by ring,
      Real.exp_add,← sq,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp]
  obtain ⟨hl',ha⟩ := r.first_spec (hl.trans (show -N ≤ -(2*β)*N by
    nlinarith only [hn,hu])) (by rw [hh]; nlinarith only [hn,q.beta])
  exact ⟨r.onArc hl' ha,by change -(-(2*β)*N)=_; ring,rfl⟩

theorem wave_reference (hb : 0 < β) :
    ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (w : SectionAt r),
      matrixCube p.G (1/Real.sqrt N) →
      ∃ v : Reference (recordContact W φ m p r h ht hp hd w), v.G = 1 := by
  filter_upwards [matrix_window hb] with N hn p r h ht hp hd w hG
  obtain ⟨_,hδ,_,hδ'⟩ := hn
  exact ⟨⟨1,Spatial.identityCube,p.G,matrixCube_of_upper p.symm p.cube,rfl,
    fun i j => ((hG i j).trans hδ').trans hδ⟩,rfl⟩

end Critical.Shield.Reset.Comparison
