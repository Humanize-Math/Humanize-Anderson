import Critical.LoopCosine
import Critical.LoopReading

/-! The data to be estimated on an actual run at its first
microscopic time. All three remainder comparisons refer to
finite measurements on the original white-noise space. -/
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

structure OriginalReading (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (e : Endpoint) (x : Body) (K N δ : ℝ) : Prop where
  times : Window N (Real.exp (e.run.time 0 + e.L))
  upper : (Real.exp (e.run.time 0 + e.L)^2)^2 ≤ N^(1/8:ℝ)
  finite : ∃ (i : Cutoff) (Q Z : KineticMatrix),
    i.ε = Real.exp (-e.L) ∧ matrixCube Q (2/Real.sqrt N) ∧
    Outer.FiniteRemainder m W i e Q x.1 (K/256) (N^(-δ)) ∧
    e.run.value 0 = Real.sqrt (Body.G x+Z).det/(d₀*e.b₀) ∧
    ∀ᶠ s in atTop, ∀ l j,
      |Z l j-e.q*Outer.cosMatrix m W i Q e.microscopicSquare s l j| ≤ e.q*(K*N^(-δ))/4096
  observe : Nonempty (e.run.Observations K N δ)

theorem tensor_remainder (hN : 4096 ≤ N) (hx : 8*m.radius ≤ N) (hl : N ≤ e.L)
    (hi : i.ε = Real.exp (-e.L)) (hQ : matrixCube Q (2/Real.sqrt N))
    (h : ∀ᶠ s in atTop, ∀ l j,
      |Z l j-e.q*Outer.cosMatrix m W i Q e.microscopicSquare s l j| ≤ e.q*(K*N^(-δ))/4096) :
    ∀ l j, |Z l j-e.q*Difference.tensor m (Real.exp (-e.L)) e.microscopicSquare Q l j| ≤
      e.q*(K*N^(-δ))/4096 := by
  have hp : N ≤ Real.exp e.L := by linarith only [hl,Real.add_one_le_exp e.L]
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hN])
  have he : 2/Real.sqrt N ≤ 1/8 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  have h₀ : matrixCube Q (1/8) := fun j k => (hQ j k).trans he
  have hf : Summable (covariance m i.ε) := by
    obtain ⟨_,_,hh⟩ := covariance_bound m
    rw [hi,Real.exp_neg]
    exact (hh (by linarith only [hN,hp]) (by linarith only [hx,hp,hN])).1
  intro l j
  rw [← hi]
  have ht : 0 ≤ e.microscopicSquare := (Real.exp_pos _).le
  have hh := Outer.cosMatrix_limit m W i ht h₀ hf l j
  exact le_of_tendsto ((hh.const_mul _).const_sub _).abs (h.mono fun _ he' => he' l j)

theorem low_mono (hk : 0 ≤ K) (hn : 0 < N)
    (h : Low m e Q x.1 (K/256) (N^(-δ))) : Low m e Q x.1 K (N^(-δ)) := by
  obtain ⟨y,h₁,h₂,h₃⟩ := h
  have hh := mul_le_mul_of_nonneg_right (show K/256 ≤ K by linarith only [hk])
    (Real.rpow_nonneg hn.le (-δ))
  have he := mul_le_mul_of_nonneg_left hh e.hq.le
  have hb := mul_le_mul_of_nonneg_left hh (sq_nonneg e.q)
  exact ⟨y,h₁.trans (by linarith only [he]),h₂.trans (by linarith only [hb]),
    h₃.trans (by linarith only [he])⟩

end Critical.Trajectory
