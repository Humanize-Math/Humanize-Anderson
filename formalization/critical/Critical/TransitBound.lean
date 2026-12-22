import Critical.TransitAgreement

/-! The gap bound at the last insertion supplies the correct
normalization uniformly over all valid records. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance transitBoundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)

theorem marker_uniform (hb : 0 < B) :
    ∀ᶠ j in atTop, ∀ z : Record.Box,
      Method.RecordValid d s (q.point j z) →
      |q.marker φ W d B s m j z| ≤ d.s.absolute j s.δ := by
  obtain ⟨T,ht⟩ := s.setup.good
  filter_upwards [q.physicalDirections_eq φ W d B s m (q.radialChoice d B s)
    (fun _ _ _ => 0) hb,scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (fits s.setup m.width.B)] with j hj ht' hf
  intro z hv
  let p := q.point j z
  obtain ⟨r,hn,he⟩ := hj p
  have he' : q.marker φ W d B s m j z = Method.recordedValue W φ d s m p r hn := he
  rw [he']
  have good := ht (scale j) ht' p.i p.size.length.ge
  obtain ⟨R,_,hi,_,he⟩ :=
    m.rawValue W φ d.s j p.i r p.c p.kinetic hn (matrixCube_of_upper p.symm p.cube)
      (add_nonneg q.hL zero_le_one) hb (Seed.point_mass p.size.length p.mass)
      (hf p.i p.size.length.ge) rfl (Method.principal_of_valid d s p hv) good hv.1
  exact (congrArg (fun x : ℝ => |x|) he).trans_le
    (d.s.absolute_bound j (Method.supply P) R s.pos (fun z => (hi z).2))

theorem marker_identical {j : ℕ} {a b : Record.Box} (h : q.point j a = q.point j b) :
    q.marker φ W d B s m j a = q.marker φ W d B s m j b := by
  unfold marker
  rw [h]

end Critical.Trajectory.Chart
