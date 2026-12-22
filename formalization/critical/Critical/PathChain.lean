import Critical.PathSlope

/-! Restore the fourth root of the observation radius before
comparing the stored reading to the physical mean. -/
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

private theorem slack {x y A B : ℝ} (h : Secant.Chain x y 0 A A) (hl : A ≤ B) :
    Secant.Chain x y 0 B B := by
  obtain ⟨k,z,f,θ,e,hx,hy,ht,he,hp⟩ := h
  refine ⟨k,z,f,θ,e,hx,hy,ht,he.trans hl,?_⟩
  intro i hi
  obtain ⟨hθ,hf,hj⟩ := hp i hi
  obtain ⟨D,hd,hm⟩ := hf.diff
  refine ⟨hθ,⟨hf.cont,hf.lip,D,hd,?_⟩,hj⟩
  filter_upwards [hm] with t ht
  exact fun hi => (ht hi).trans (mul_le_mul_of_nonneg_left hl hθ)

def ReadingBudget (β C σ : ℝ) (j : ℕ) : Prop :=
  ∀ l ≤ j+1, ∀ x Y : ℝ, Secant.Held x (-Y / (β*scale l)^(1/4:ℝ))
    C (scale j) (2*σ) →
    let e := C/8 * Real.exp (-σ*scale j)
    Secant.Chain (-((β*scale l)^(1/4:ℝ))*x) Y 0 (e/4) (e/4)

theorem reading_budget {β C σ : ℝ} (hb : 0 < β) (hC : 7 ≤ C) (hσ : 0 < σ) :
    ∀ᶠ j in atTop, ReadingBudget β C σ j := by
  have hc : 1 ≤ C := by linarith only [hC]
  have hh := (scale_exp_tendsto (show 0 < 3*σ by positivity)).eventually
    (ge_mem_nhds (by linarith only [hc] : (0:ℝ) < C/32))
  filter_upwards [Secant.held_mass_scale hb hσ,Secant.held_eventually (F := ℝ) hc hσ,hh]
    with j h₁ h₂ h₃
  intro l hl x Y h
  apply slack (h₂ _ _ (h₁ l hl x Y C (zero_le_one.trans hc) h))
  change Real.exp (-(4*σ)*scale j) ≤ C/8 * Real.exp (-σ*scale j) / 4
  rw [show -(4*σ)*scale j = -(3*σ)*scale j + -σ*scale j by ring,Real.exp_add]
  exact (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans_eq (by ring)

def LineSamples {N : ℝ} (p : Record.Point N q.L) (j l : ℕ)
    (x X Y C ρ σ a : ℝ) (J : ℕ) : Prop :=
  let F := q.physicalMean φ W d B s m mesh l p.i p.G
  let R := (d.s.β*scale l)^(1/4:ℝ)
  q.LineHistory φ W d B s m mesh p j l x ρ a J ∧
  Secant.Held (F x) (-X/R) C (scale j) (2*σ) ∧
  Secant.Held (F p.c) (-Y/R) C (scale j) (2*σ)

variable {q φ W d B s m mesh} {N : ℝ} {p : Record.Point N q.L} {j l J : ℕ}
    {x X Y C D ρ σ a : ℝ}

theorem LineSamples.segment (h : q.LineSamples φ W d B s m mesh p j l x X Y C ρ σ a J)
    (hs : q.SlopeReduction φ W d B s m mesh j C D ρ a J)
    (hb : ReadingBudget d.s.β C σ j) (hj : j ≤ l) (hl : l ≤ j+1)
    (hlo : scale l ≤ N) (hhi : N ≤ 2*scale l)
    (hn : matrixCube p.G ((10*s.δ)/256)) (he : matrixCube p.G (D/scale j))
    (hy : |p.i.y*Real.sqrt p.G.det/N-1| ≤ 2*d.s.β/1000)
    (hx : |x| ≤ q.L*Real.exp (2*N)) :
    MarkedSegment (q.physicalMean φ W d B s m mesh l p.i p.G)
      (d.s.β*scale l) N (C/7*scale j^(-ρ)) (C/8 * Real.exp (-σ*scale j))
      x p.c X Y :=
  ⟨hs l hj hl p hlo hhi hn he hy hx h.1,hb l hl _ _ h.2.1,hb l hl _ _ h.2.2⟩

end Critical.Trajectory.Chart
