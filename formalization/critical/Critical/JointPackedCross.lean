import Critical.JointScopedCross
import Critical.JointGood

/-! Mass comparisons whose good events are expressed by the local
cluster count, the fallback margin, and the full-inverse fourth power.
Only relaxed activation bounds and physical origins are used here. -/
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

def PackedMass (x ρ S a : ℝ) (J f : ℕ) : Prop :=
  let w := (N/(d.s.β*scale j))^(1/4:ℝ)
  let K := (d.s.data j).K
  let y := p.i.y*Real.sqrt p.G.det/N-1
  let hg := matrixCube_of_upper p.symm p.cube
  let A := q.lineOperator φ W d B s m mesh p j hr hn

  (∀ c ∈ uIoo x p.c, RunsIn W φ scope (q.L+1) B (scale j) p.i c y hg ∧
    (supply P).real {z | (K^2*S^a)^2/2 < fourth (resolved (A c z) zeroMode)} ≤
      Real.exp (-80*scale j) ∧ m.fewBad W φ p.i (mesh j p.i hr) hn hg c J f) ∧
  ∀ᵐ c : ℝ, c ∈ uIoo x p.c →
    |q.anchor φ W d B s m mesh p j hr hn c - w| ≤ S^(-ρ)/16

variable (align : ℕ → Record.Box → Record.Box → ℝ)

def PackedCross (p z : ℕ → Record.Box) (k l : ℕ) (ρ A N σ a : ℝ) (J f : ℕ) : Prop :=
  let r := q.point k (z k)
  let F := q.physicalMean φ W d B s m mesh l r.i r.G
  let x := align k (p k) (z k)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
      (hn : 0 < (⌊r.i.length⌋₊:ℝ)),
    q.PackedMass φ W d B s m mesh r l hr hn scope x ρ N a J f) ∧
  Secant.Held (F x) (q.unscaled d l (p l)) A N (2*σ) ∧
  Secant.Held (F r.c) (q.unscaled d l (z l)) A N (2*σ)

def Recovery (J f : ℕ) (N : ℝ) : Prop :=
  ∀ (i : Cutoff) (c x : ℝ) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Seed.Mesh s.setup N (Seed.micro (q.L+1) B i)),
    RunsIn W φ scope (q.L+1) B N i c x hG →
    m.fewBad W φ i r hn hG c J f → ∀ S : ℝ, 0 < S → S ≤ N →
      m.RareHistory W φ i r hn hG c S (spread i J f) (i.length^f) J

theorem recovery (hB : 0 < B) (prof : m.Profiles)
    (origin : ∀ v, scope v → v.Origin W φ (q.L+1) B)
    (trust : ∃ T : ℝ, ∀ v, scope v → T ≤ v.i.length →
      ∀ j < v.r.k, v.trusted (supply P) j) (J f : ℕ) :
    ∀ᶠ N in atTop, q.Recovery φ W d B s m scope J f N := by
  obtain ⟨T,ht⟩ := trust
  filter_upwards [m.history_rare W φ prof (add_nonneg q.hL zero_le_one) hB J f,
    eventually_ge_atTop T] with N hN hT
  intro i c x G hG hn r ha
  have hp := origin _ (ha hn r)
  exact hN hG hn r hp (ht _ (ha hn r) (hT.trans hp.start.low))

theorem packed_cross (p z : ℕ → Record.Box) (k l : ℕ) {ρ A S σ a : ℝ} {J f : ℕ}
    (hu : q.Recovery φ W d B s m scope J f (scale l))
    (hs : 0 < S) (hs' : S ≤ scale l) (ht : 1 ≤ scale k)
    (h : q.PackedCross φ W d B s m mesh scope align p z k l ρ A S σ a J f) :
    q.ScopedCross φ W d B s m mesh scope align p z k l ρ A S σ a J := by
  let r := q.point k (z k)
  have he : 1 ≤ r.i.length := ht.trans r.size.length.ge
  have hp := r.i.length_pos
  refine ⟨?_,h.2⟩
  intro hr hn
  obtain ⟨hm,hA⟩ := h.1 hr hn
  refine ⟨spread r.i J f,r.i.length^f,one_le_pow₀ (one_le_pow₀ he),by positivity,?_,hA⟩
  intro c hc
  obtain ⟨hx,hy,hz⟩ := hm c hc
  exact ⟨hx,hy,hu _ _ _ _ _ _ hx hz S hs hs'⟩

end Critical.Trajectory.Chart
