import Critical.JointInput
import Critical.JointMhold
import Critical.SeedDefect

/-! Reducibility of the mass comparison to interior row bounds,
uniformly over the three choices of cutoff and observation radius. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)

def RowCross (p z : ℕ → Record.Box) (k l : ℕ) (α A N σ a : ℝ) : Prop :=
  let r := q.point k (z k)
  let F := q.physicalMean φ W d B s m mesh l r.i r.G
  let x := align k (p k) (z k)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
      (hn : 0 < (⌊r.i.length⌋₊:ℝ))
      (h : Response (q.lineOperator φ W d B s m mesh r l hr hn)),
    q.MassRows φ W d B s m mesh r l hr hn h x α N a) ∧
  Secant.Held (F x) (q.unscaled d l (p l)) A N (2*σ) ∧
  Secant.Held (F r.c) (q.unscaled d l (z l)) A N (2*σ)

def RowReduction (j : ℕ) : Prop :=
  ∀ (p z : ℕ → Record.Box) (k l : ℕ), j ≤ l → l ≤ k → k ≤ j+1 →
    matrixCube (z k).matrix ((10*s.δ)/256) →
    |Record.Box.clock k (z k) / scale k - 1| ≤ 2*d.s.β/1000 →
    |align k (p k) (z k)| ≤ q.L*Real.exp (2*scale k) →
    ∀ α A σ a : ℝ, 0 ≤ a →
      q.RowCross φ W d B s m mesh align p z k l α A (scale j) σ a →
      q.MomentCross φ W d B s m mesh align p z k l α A (scale j) σ (d.s.β/4) a

theorem row_reduction (hB : 0 < B) (norms : Collar.normalized m) :
    ∀ᶠ j in atTop, q.RowReduction φ W d B s m mesh align j := by
  obtain ⟨T,ht⟩ := s.setup.good
  obtain ⟨D,hd⟩ := eventually_atTop.mp (fits s.setup m.width.B)
  let M := 1 + Real.log (8*(q.L+1+B+1))/2
  have hβ := s.beta
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop D),
    scale_tendsto.eventually (eventually_ge_atTop (20*M/d.s.β)),
    scale_tendsto.eventually (eventually_ge_atTop (4/d.s.β)),
    scale_tendsto.eventually (eventually_ge_atTop 1)] with j h₁ h₂ h₃ h₄ h₅
  intro p z k l hj hl hk hn hc hx α A σ a ha hm
  let r := q.point k (z k)
  have hlo : scale l ≤ r.i.length := (scale_mono hl).trans r.size.length.ge
  have hhi : r.i.length ≤ 2*scale l := by
    rw [r.size.length,mul_comm,← scale_succ]
    exact scale_mono (hk.trans (Nat.succ_le_succ hj))
  have good := ht (scale l) (h₁.trans (scale_mono hj)) r.i hlo
  have fit := hd (scale l) (h₂.trans (scale_mono hj)) r.i hlo
  have hp : Seed.Principal r.kinetic := by
    apply Seed.recorded_principal
    intro a b
    exact (hn a b).trans (by linarith only [s.small])
  have hu : M ≤ d.s.β*scale l/20 := by
    linarith only [(div_le_iff₀ hβ).mp (h₃.trans (scale_mono hj))]
  refine ⟨?_,hm.2⟩
  intro hr ht h
  exact q.moments_of_rows φ W d B s m mesh r l hr ht h hx hB hhi hu hc ha h₅ (scale_mono hj)
    (by linarith only [(div_le_iff₀ hβ).mp h₄]) fit hp good norms (hm.1 hr ht h)

end Critical.Trajectory.Chart
