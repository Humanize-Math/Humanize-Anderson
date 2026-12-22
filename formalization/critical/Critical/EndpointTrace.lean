import Critical.FieldInsertions

/-!
The terminal estimate uses the constructed residual basis. The finite mass corridor is a
condition on the two outer shooting faces, not on the selected midpoint.
-/
noncomputable section
namespace Critical.Trajectory
open PAM4D FixedMass MeasureTheory Filter Topology TerminalSpectrum
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {K : Type*} (d : Model K) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u B ξ a : ℝ)

/-- The residual basis can be chosen independently of the mass and the
constant Gaussian. All interpolation costs refer to a fixed terminal law. -/
structure EndpointTrace where
  C : ℝ
  β : ℝ
  large : 160000 ≤ C
  pos : 0 < β
  small : 5*β+a ≤ ξ
  size : 4 + 3*C*Real.exp 2 + C ≤ B ∧ 3*C+2*Wegner.constant*C ≤ B
  stages : ∀ R : ℝ, 0 < R → ∀ᶠ i in Cutoff.approach u,
    ∀ b : ℝ, |b| ≤ R →
      Nonempty (Layers φ W i (parameter d i b) (scale (d.last i)) C β)

variable {u B ξ a d φ W} [TopologicalSpace K]

theorem EndpointTrace.terminal (h : EndpointTrace d φ W u B ξ a)
    (control : Control d φ W u) (ha : 0 < a) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in Cutoff.approach u, ∀ b : ℝ, |b| ≤ R →
      Nonempty (Projected Ω (physicalLaw φ W i (parameter d i b)) B ξ a (scale (d.last i))) := by
  obtain ⟨L,hL⟩ := control.outer
  filter_upwards [control.strips,d.covers, hL, h.stages R hR,
    terminal_rates h.pos,physical_clip_rate φ W ha,mass_envelope L R]
    with i hi hn hlo hst hp hc hm
  have hb : |(d.plan i).base| ≤ L * Real.exp (2*i.length) := by
    have H := ((d.plan i).safe hi).1
    exact abs_le.mpr ⟨hlo.1.trans H.1,H.2.trans hlo.2⟩
  intro b hbr
  exact projected (selected φ W i) (hm _ hn.1 hn.2 _ _ hb hbr) (hp _ hn.1 hn.2) (hc _ hn.1 hn.2)
    h.large h.pos ha h.small h.size ((hst b hbr).some.stages (selected φ W i))

end Critical.Trajectory
