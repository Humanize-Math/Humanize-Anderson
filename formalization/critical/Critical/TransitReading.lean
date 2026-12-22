import Critical.TransitVertex
import Critical.JointCenter

/-! A bounded storage coordinate derived from the actual terminal
resolvent, using the same measurement mesh as the slope comparison. -/
noncomputable section
namespace Critical.Record.Box
open Set
set_option maxHeartbeats 130000

def writeValue (z : Box) (M a : ℝ) : Box :=
  (z.1,projIcc _ _ (by norm_num) (a/M),z.2.2)

theorem writeValue_read (z : Box) {M a : ℝ} (hm : 0 < M) (h : |a| ≤ M) :
    (z.writeValue M a).reading M = a := by
  have hh : a/M ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,← abs_le,abs_div,abs_of_pos hm,div_le_iff₀ hm,one_mul]
    exact h
  change (projIcc (-1:ℝ) 1 (by norm_num) (a/M) : ℝ)*M = a
  rw [projIcc_of_mem (by norm_num) hh]
  exact div_mul_cancel₀ _ hm.ne'

end Critical.Record.Box


namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance transitReadingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)

def marker (j : ℕ) (z : Record.Box) : ℝ :=
  let p := q.point j z
  signedMean (d.s.β * scale j) (q.physicalMean φ W d B s m (q.radialChoice d B s) j p.i p.G) p.c

theorem marker_bound (hb : 0 < B) :
    ∀ᶠ j in atTop, ∀ z : Record.Box,
      Method.Available W φ d s m (q.point j z) B → Method.RecordValid d s (q.point j z) →
      |q.marker φ W d B s m j z| ≤ d.s.absolute j s.δ := by
  filter_upwards [q.physicalDirections_eq φ W d B s m (q.radialChoice d B s)
    (fun _ _ _ => 0) hb] with j hj
  intro z ha hv
  obtain ⟨r,hn,he⟩ := hj (q.point j z)
  have he' : q.marker φ W d B s m j z =
      Method.recordedValue W φ d s m (q.point j z) r hn := he
  rw [he']
  exact Method.recordedValue_bound W φ d s m _ r hn q.hL hb ha hv

theorem marker_read {j : ℕ} {z : Record.Box}
    (h : |q.marker φ W d B s m j z| ≤ d.s.absolute j s.δ) :
    (z.writeValue (d.s.absolute j s.δ) (q.marker φ W d B s m j z)).reading
      (d.s.absolute j s.δ) = q.marker φ W d B s m j z := by
  apply Record.Box.writeValue_read _ _ h
  unfold Schedule.absolute
  have hb := s.beta
  have hs := s.pos
  have := scale_pos j
  positivity

end Critical.Trajectory.Chart
