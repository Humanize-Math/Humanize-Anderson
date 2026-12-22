import Critical.WardComparisonLimit
import Critical.WardTen
import Critical.LoopOriginal

/-! The three comparisons now refer to one operator on the
physical torus. All frequencies have been restored. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

open TwoLoop.Return FirstContact PAM4D
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {C : ℝ} {i : Cutoff} {Z : KineticMatrix}

open FirstContact.Outer
open scoped FixedMass InnerProductSpace
local instance diagReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def probeValue (V : Ω → UnitTorusOperator) (k : Grid 4) (z : Ω) : ℂ :=
  ⟪torusOperatorMode 1 k,V z (torusOperatorMode 1 k)⟫_ℂ

structure OperatorReading (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (e : Endpoint) (x : Body) (K N δ : ℝ) : Prop where
  times : Window N (Real.exp (e.run.time 0 + e.L))
  upper : (Real.exp (e.run.time 0 + e.L)^2)^2 ≤ N^(1/8:ℝ)
  comparison : ∃ (i : Cutoff) (Q : KineticMatrix) (h : matrixCube Q (1/8))
      (V : Ω → UnitTorusOperator),
    let F := probeValue V
    let A := diagValue m W i h e.microscopicSquare x.2.1 e.q x.1
    i.ε = Real.exp (-e.L) ∧ matrixCube Q (2/Real.sqrt N) ∧
    CenterComparison P e K N δ (F 0) (A 0) ∧
    e.run.value 0 = Real.sqrt (Body.G x+measuredMatrix P F).det/(d₀*e.b₀) ∧
    ∀ l j, |cosine P F l j - cosine P A l j| < e.q*(K*N^(-δ))/4096/2
  observe : Nonempty (e.run.Observations K N δ)

theorem operator_readings (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (J : ℝ) :
    ∀ᶠ N in atTop, ∀ {M β K δ : ℝ} {e : Endpoint} {x : Body},
      N ≤ M → β ≤ 1 → Body.Safe β J M x → Body.AtPoint e M x →
      1 ≤ K → δ ∈ Ioc (0:ℝ) (1/100) → OperatorReading m W e x K N δ →
      OriginalReading m W e x K N δ := by
  obtain ⟨_,_,h⟩ := covariance_bound m
  filter_upwards [finite_upper m W J,finite_variance m W J,
    eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (8*m.radius)] with N hu hv hn hx
  intro M β K δ e x hm hb hs he hk hd hr
  obtain ⟨i,Q,hQ,V,hi,hh,hc,hval,ht⟩ := hr.comparison
  have hp : N ≤ Real.exp e.L := by linarith only [hm,he.length,Real.add_one_le_exp e.L]
  have hf : Summable (covariance m i.ε) := by
    rw [hi,Real.exp_neg]
    exact (h (by linarith only [hp,hn]) (by linarith only [hp,hx,hn])).1
  have hq := (he.bounds hs hb (by linarith only [hn]) hm).1
  refine ⟨hr.times,hr.upper,⟨i,Q,measuredMatrix P (probeValue V),hi,hh,?_,hval,?_⟩,hr.observe⟩
  · exact hc.finite.compare hn hd.1 hk hq he.variance.symm
      (hu hm hb hs he hi hh hr.times hr.upper)
      (hv hm hb hs he hi hh hr.times hr.upper hd.2)
  exact close_cosines m W i hQ (show 0 < e.microscopicSquare from Real.exp_pos _)
    hf x.2.1 e.q x.1 ht

end Critical.Trajectory
