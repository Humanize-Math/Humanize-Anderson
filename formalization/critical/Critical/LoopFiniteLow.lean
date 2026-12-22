import Critical.LoopMomentLimit

/-! A sufficient remainder estimate expressed wholly with
finite products of the original random Fourier coefficients. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}

def FiniteRemainder (p : TwoLoop.Endpoint) (Q : KineticMatrix) (c K a : ℝ) : Prop :=
  ∃ y : ℝ, |y+p.D/8*p.b₀| ≤ p.q*(K*a)/24 ∧
    ∀ᶠ s in (atTop : Filter (Finset I)),
      |y-meanPoly φ W i p Q c s| ≤ p.q*(K*a)/24 ∧
      |p.b₀-variancePoly φ W i p Q c s| ≤ p.q^2*(K*a)/6

theorem finite_low (hn : 4096 ≤ N) (hx : 8*φ.radius ≤ N) (hl : N ≤ p.L)
    (hw : Window N (Real.exp (p.run.time 0 + p.L)))
    (hi : i.ε = Real.exp (-p.L)) (hQ : matrixCube Q (2/Real.sqrt N))
    (h : FiniteRemainder φ W i p Q c K a) :
    Low φ p Q c K a := by
  obtain ⟨y,hy,h⟩ := h
  obtain ⟨hm,hv⟩ := moment_limits φ W i hn hx hl hw hi hQ c
  exact ⟨y,le_of_tendsto (hm.const_sub y).abs (h.mono fun _ he => he.1),
    le_of_tendsto (hv.const_sub p.b₀).abs (h.mono fun _ he => he.2),hy⟩

end Critical.Trajectory.FirstContact.Outer
