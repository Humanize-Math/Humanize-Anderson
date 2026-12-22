import Critical.JointOffCloud

/-! The two-path input retains only per-probe exceptional events.
The small-ball probabilities follow from the observed projections. -/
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

def OffMass (x ρ S a : ℝ) (f : ℕ) : Prop :=
  let w := (N/(d.s.β*scale j))^(1/4:ℝ)
  let K := (d.s.data j).K
  let y := p.i.y*Real.sqrt p.G.det/N-1
  let hg := matrixCube_of_upper p.symm p.cube
  let A := q.lineOperator φ W d B s m mesh p j hr hn

  (∀ c ∈ uIoo x p.c, RunsIn W φ scope (q.L+1) B (scale j) p.i c y hg ∧
    (supply P).real {z | (K^2*S^a)^2/2 < fourth (resolved (A c z) zeroMode)} ≤
      Real.exp (-80*scale j) ∧ (∀ l < (mesh j p.i hr).k, ∀ u,
      (supply P).real (m.localFault W φ p.i (mesh j p.i hr) hn hg c f l u) ≤
        Real.exp (-(|m.badRate|+12)*p.i.length))) ∧
  ∀ᵐ c : ℝ, c ∈ uIoo x p.c →
    |q.anchor φ W d B s m mesh p j hr hn c - w| ≤ S^(-ρ)/16

variable (align : ℕ → Record.Box → Record.Box → ℝ)

def OffCross (p z : ℕ → Record.Box) (k l : ℕ) (ρ A N σ a : ℝ) (f : ℕ) : Prop :=
  let r := q.point k (z k)
  let F := q.physicalMean φ W d B s m mesh l r.i r.G
  let x := align k (p k) (z k)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
      (hn : 0 < (⌊r.i.length⌋₊:ℝ)),
    q.OffMass φ W d B s m mesh r l hr hn scope x ρ N a f) ∧
  Secant.Held (F x) (q.unscaled d l (p l)) A N (2*σ) ∧
  Secant.Held (F r.c) (q.unscaled d l (z l)) A N (2*σ)

def OffEstimate (κ₀ N : ℝ) : Prop :=
  ∀ (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Seed.Mesh s.setup N (Seed.micro (q.L+1) B i)),
    RunsIn W φ scope (q.L+1) B N i c x hG →
    m.SmallInput W φ i r hn hG c κ₀ κ₀ (|m.badRate|+12)

theorem off_estimate {J : ℝ}
    (a : Alarm.OffBall.Tests W φ m (q.L+1) B scope J (|m.badRate|+12))
    (hc : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (ht : TalentiSharpSobolev4) (hh : 103 < m.H) (hj : 1 ≤ J) (hJ : 8*(10*s.setup.δ)*J < 1/100) :
    ∃ κ₀ > 0, ∀ᶠ N in atTop, q.OffEstimate φ W d B s m scope κ₀ N := by
  obtain ⟨κ₀,hκ,T,hT⟩ := a.uniform (by positivity) hc ht hh hj hJ
  refine ⟨κ₀,hκ,?_⟩
  filter_upwards [eventually_ge_atTop T] with N hN
  intro i c x G hG hn r ha
  have hp := a.origin _ (ha hn r)
  exact hT _ _ _ _ _ _ _ (hN.trans hp.start.low) (ha hn r)

theorem off_mass {x ρ S a κ₀ : ℝ} {f : ℕ}
    (hu : q.OffEstimate φ W d B s m scope κ₀ (scale j))
    (h : q.OffMass φ W d B s m mesh p j hr hn scope x ρ S a f) :
    q.BallMass φ W d B s m mesh p j hr hn scope x ρ S a κ₀ κ₀ f := by
  refine ⟨?_,h.2⟩
  intro c hc
  obtain ⟨hx,hy,hz⟩ := h.1 c hc
  exact ⟨hx,hy,hu _ _ _ _ _ _ hx,hz⟩

theorem off_cross (p z : ℕ → Record.Box) (k l : ℕ) {ρ A S σ a κ₀ : ℝ} {f : ℕ}
    (hu : q.OffEstimate φ W d B s m scope κ₀ (scale l))
    (h : q.OffCross φ W d B s m mesh scope align p z k l ρ A S σ a f) :
    q.BallCross φ W d B s m mesh scope align p z k l ρ A S σ a κ₀ κ₀ f :=
  ⟨fun hr hn => q.off_mass φ W d B s m mesh _ _ hr hn scope hu (h.1 hr hn),h.2⟩

end Critical.Trajectory.Chart
