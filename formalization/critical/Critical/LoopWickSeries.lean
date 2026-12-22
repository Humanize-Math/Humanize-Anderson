import Critical.LoopFourth

/-! Absolute convergence of the two Wick series at an actual
microscopic measurement, with no summability input on the noise. -/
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

def secondTerm (Q : KineticMatrix) (τ : ℝ) (k : I) :=
  (rawCov φ W i (-k) k).re * greenAt Q τ k

theorem second_eq : secondTerm φ W i Q τ = TwoLoop.Return.first φ i.ε τ Q := by
  ext j
  rw [secondTerm,diagonal_noise,Complex.ofReal_re]
  rfl

theorem wick_series (hn : 4096 ≤ N) (hx : 8*φ.radius ≤ N) (hl : N ≤ p.L)
    (hw : Window N (Real.exp (p.run.time 0 + p.L)))
    (hi : i.ε = Real.exp (-p.L)) (hQ : matrixCube Q (2/Real.sqrt N)) :
    Summable (TwoLoop.Return.first φ i.ε p.microscopicSquare Q) ∧
    HasSum (lattice φ i.ε p.microscopicSquare Q)
      (sumZ φ i.ε p.microscopicSquare Q) := by
  have hp : N ≤ Real.exp p.L := by linarith only [hl,Real.add_one_le_exp p.L]
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have he : 2/Real.sqrt N ≤ 1/8 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  have h₀ : matrixCube Q (1/8) := fun j k => (hQ j k).trans he
  have hh : ((Real.exp p.L)⁻¹*Real.exp (p.run.time 0+p.L))^2 = p.microscopicSquare := by
    change _ = Real.exp (2*p.run.time 0)
    rw [← Real.exp_neg,← Real.exp_add,show -p.L+(p.run.time 0+p.L) = p.run.time 0 by ring,
      sq,← Real.exp_add,two_mul]
  have hu := hw.sizes (by linarith only [hn]) hp
  rw [hi,Real.exp_neg,← hh]
  refine ⟨?_,(sum_compare φ (by positivity) he hQ (Real.exp_pos _) (hx.trans hp)
    (Real.exp_pos _) hu).1⟩
  obtain ⟨_,_,h⟩ := first_control φ
  apply (h (by linarith only [hn,hp]) (by linarith only [hn,hp,hx]) (by positivity) ?_ h₀).1
  rw [mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  linarith only [hu,sq_nonneg (Real.exp (p.run.time 0+p.L))]

end Critical.Trajectory.FirstContact.Outer
