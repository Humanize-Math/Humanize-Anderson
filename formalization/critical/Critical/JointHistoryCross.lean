import Critical.JointClusterCross
import Critical.JointHistory

/-! Sufficient estimates on individual mass histories for a
comparison along the mass interval. -/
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

def MassHistory (x ρ S a : ℝ) (J : ℕ) : Prop :=
  let w := (N/(d.s.β*scale j))^(1/4:ℝ)
  let K := (d.s.data j).K
  let y := p.i.y*Real.sqrt p.G.det/N-1
  let hg := matrixCube_of_upper p.symm p.cube
  let A := q.lineOperator φ W d B s m mesh p j hr hn
  ∃ D U : ℝ, 1 ≤ D ∧ 0 < U ∧
  (∀ c ∈ uIoo x p.c, Alarm.Numbers W φ m (q.L+1) B (scale j) p.i c y hg ∧
    (supply P).real {z | (K^2*S^a)^2/2 < fourth (resolved (A c z) zeroMode)} ≤
      Real.exp (-80*scale j) ∧ m.RareHistory W φ p.i (mesh j p.i hr) hn hg c S D U J) ∧
  ∀ᵐ c : ℝ, c ∈ uIoo x p.c →
    |q.anchor φ W d B s m mesh p j hr hn c - w| ≤ S^(-ρ)/16

theorem cluster_mass {x ρ S a : ℝ} {J : ℕ}
    (hc : m.Compressed W φ (2*J) (scale j)) (hx : |x| ≤ q.L*Real.exp (2*N))
    (hb : 0 < B) (hN : scale j ≤ N) (hs : 0 < S) (hS : S ≤ scale j)
    (hp : Seed.Principal p.kinetic) (ha : Ladder.price (2*J) ≤ a)
    (h : q.MassHistory φ W d B s m mesh p j hr hn x ρ S a J) :
    q.MassCluster φ W d B s m mesh p j hr hn x ρ S a := by
  obtain ⟨D,U,hD,hU,hu,hv⟩ := h
  refine ⟨fun c hcx => ⟨(hu c hcx).1,(hu c hcx).2.1⟩,?_⟩
  filter_upwards [hv] with c hA
  intro hcx
  refine ⟨hA hcx,?_⟩
  have ht : uIoo x p.c ∈ 𝓝[≠] c := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hcx)
  filter_upwards [ht] with v hvx
  exact m.history_rows W φ p.i (mesh j p.i hr) hn (matrixCube_of_upper p.symm p.cube)
    hc (hN.trans p.size.length.ge) (add_nonneg q.hL zero_le_one) hb
    (open_mass p hx (uIoo_subset_uIcc _ _ hcx)).le
    (open_mass p hx (uIoo_subset_uIcc _ _ hvx)).le hp hs hS hU ha hD
    (hu c hcx).2.2 (hu v hvx).2.2

variable (align : ℕ → Record.Box → Record.Box → ℝ)

def HistoryCross (p z : ℕ → Record.Box) (k l : ℕ) (ρ A N σ a : ℝ) (J : ℕ) : Prop :=
  let r := q.point k (z k)
  let F := q.physicalMean φ W d B s m mesh l r.i r.G
  let x := align k (p k) (z k)
  (∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B r.i)))
      (hn : 0 < (⌊r.i.length⌋₊:ℝ)),
    q.MassHistory φ W d B s m mesh r l hr hn x ρ N a J) ∧
  Secant.Held (F x) (q.unscaled d l (p l)) A N (2*σ) ∧
  Secant.Held (F r.c) (q.unscaled d l (z l)) A N (2*σ)

theorem cluster_cross (p z : ℕ → Record.Box) (k l : ℕ) {ρ A S σ a : ℝ} {J : ℕ}
    (hc : m.Compressed W φ (2*J) (scale l)) (hb : 0 < B) (hs : 0 < S) (hS : S ≤ scale l)
    (hl : l ≤ k) (hm : matrixCube (z k).matrix ((10*s.δ)/256))
    (hx : |align k (p k) (z k)| ≤ q.L*Real.exp (2*scale k))
    (ha : Ladder.price (2*J) ≤ a)
    (h : q.HistoryCross φ W d B s m mesh align p z k l ρ A S σ a J) :
    q.ClusterCross φ W d B s m mesh align p z k l ρ A S σ a := by
  have hp : Seed.Principal (q.point k (z k)).kinetic := by
    apply Seed.recorded_principal
    intro x y
    exact (hm x y).trans (by linarith only [s.small])
  exact ⟨fun hr hn => q.cluster_mass φ W d B s m mesh _ _ hr hn hc hx hb
    (scale_mono hl) hs hS hp ha (h.1 hr hn),h.2⟩

end Critical.Trajectory.Chart
