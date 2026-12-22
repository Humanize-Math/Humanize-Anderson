import Critical.JointHistoryPaths
import Critical.ContactAlarms

/-! A common class of admissible physical experiments for all masses
in the interior of a comparison interval. A single uniform estimate
on that class supplies all per-mass activation probabilities. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  {N : ℝ} (p : Record.Point N q.L) (j : ℕ)
  (hr : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i)))
  (hn : 0 < (⌊p.i.length⌋₊:ℝ))

variable (scope : Alarm.Course (Space Ω) m → Prop)

def UniformAlarms (T : ℝ) : Prop :=
  ∀ (N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)), T ≤ i.length →
    RunsIn W φ scope (q.L+1) B N i c x hG →
    Alarm.Numbers W φ m (q.L+1) B N i c x hG
def ScopedMass (x ρ S a : ℝ) (J : ℕ) : Prop :=
  let w := (N/(d.s.β*scale j))^(1/4:ℝ)
  let K := (d.s.data j).K
  let y := p.i.y*Real.sqrt p.G.det/N-1
  let hg := matrixCube_of_upper p.symm p.cube
  let A := q.lineOperator φ W d B s m mesh p j hr hn
  ∃ D U : ℝ, 1 ≤ D ∧ 0 < U ∧
  (∀ c ∈ uIoo x p.c, RunsIn W φ scope (q.L+1) B (scale j) p.i c y hg ∧
    (supply P).real {z | (K^2*S^a)^2/2 < fourth (resolved (A c z) zeroMode)} ≤
      Real.exp (-80*scale j) ∧ m.RareHistory W φ p.i (mesh j p.i hr) hn hg c S D U J) ∧
  ∀ᵐ c : ℝ, c ∈ uIoo x p.c →
    |q.anchor φ W d B s m mesh p j hr hn c - w| ≤ S^(-ρ)/16

variable (align : ℕ → Record.Box → Record.Box → ℝ)

def ScopedCross (p z : ℕ → Record.Box) (k l : ℕ) (ρ A N σ a : ℝ) (J : ℕ) : Prop :=
  let r := q.point k (z k)
  let F := q.physicalMean φ W d B s m mesh l r.i r.G
  let x := align k (p k) (z k)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
      (hn : 0 < (⌊r.i.length⌋₊:ℝ)),
    q.ScopedMass φ W d B s m mesh r l hr hn scope x ρ N a J) ∧
  Secant.Held (F x) (q.unscaled d l (p l)) A N (2*σ) ∧
  Secant.Held (F r.c) (q.unscaled d l (z l)) A N (2*σ)

theorem scoped_cross (p z : ℕ → Record.Box) (k l : ℕ) {ρ A S σ a T : ℝ} {J : ℕ}
    (hu : q.UniformAlarms φ W d B s m scope T)
    (ht : T ≤ scale k)
    (h : q.ScopedCross φ W d B s m mesh scope align p z k l ρ A S σ a J) :
    q.HistoryCross φ W d B s m mesh align p z k l ρ A S σ a J := by
  let r := q.point k (z k)
  have he : T ≤ r.i.length := ht.trans r.size.length.ge
  refine ⟨?_,h.2⟩
  intro hr hn
  obtain ⟨D,U,hD,hU,hm,hA⟩ := h.1 hr hn
  exact ⟨D,U,hD,hU,fun c hc => ⟨hu _ _ _ _ _ he (hm c hc).1,(hm c hc).2⟩,hA⟩

end Critical.Trajectory.Chart
