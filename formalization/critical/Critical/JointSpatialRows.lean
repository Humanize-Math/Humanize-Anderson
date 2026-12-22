import Critical.JointCompression
import Critical.JointRowProbability

/-! A version of the active clusters criterion using only the actual
full inverse. The same fourth power and occupied volume estimates
work for every local variational probe on both histories. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c v S a D U : ℝ} {K : ℕ} {s : Plan β}
  (m : Method s.setup) (i : Cutoff) (r : Mesh s.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

def SpatialCluster (c v S D U : ℝ) (K : ℕ) (z : Space Ω) : Prop :=
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let n : ℝ := ⌊i.length⌋₊
  let F := m.masksAt W φ i r d a hn v z
  let H := m.masksAt W φ i r d a hn c z
  let Q := fun w k => (m.live W φ i r B w d a hn k).start
  (∀ x, ¬ Ladder.chain (m.edge r n D F H) (K+1) x) ∧
    ∀ k < r.k, m.fraction i r (n := n) F H D (Ladder.leakage S K) U k ∧
      ∀ w, w = c ∨ w = v →
        m.clean i r (n := n) a k (Q w k) z ∧ m.spatial i r (sensorRef s.setup a) U k ((Q w k).A z)

theorem cluster_of_spatial (hc₀ : m.Compressed W φ K N)
    (hN : N ≤ i.length) (hl : 0 ≤ L) (hb : 0 < B)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    (hp : Principal (matrixKinetic G hG)) (hs : 0 < S) (hS : S ≤ N) (hu : 0 < U)
    {z : Space Ω} (h : m.SpatialCluster W φ i r hn hG c v S D U K z) :
    m.Cluster W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn c v S D K z := by
  refine ⟨h.1,?_⟩
  intro k hk w hw
  obtain ⟨hf,hq⟩ := h.2 k hk
  obtain ⟨hclean,hfull⟩ := hq w hw
  have hm : |w-1| ≤ L/i.ε^2 := by rcases hw with rfl|rfl <;> assumption
  obtain ⟨⟨u⟩,ε,h₀,h₁,h₂⟩ := hc₀ i r hG hn hN hl hb hm hp k hk z S hs hS
  exact ⟨hclean,m.sparse_full i r hn (sensorRef s.setup (matrixHeat G hG)) _ _ hk hu
    (by unfold Ladder.leakage; positivity) h₀ h₁ u hf hfull h₂⟩

theorem spatial_rows (hc₀ : m.Compressed W φ K N)
    (hN : N ≤ i.length) (hl : 0 ≤ L) (hb : 0 < B)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    (hp : Principal (matrixKinetic G hG)) (hs : 0 < S) (hS : S ≤ N) (hu : 0 < U)
    (ha : Ladder.price K ≤ a)
    (h : (supply P).real {z | ¬ m.SpatialCluster W φ i r hn hG c v S D U K z} ≤
      Real.exp (-m.badRate*N)) : m.RegularRows W φ i r hn hG c v S a := by
  refine ⟨K,D,ha,(measureReal_mono ?_).trans h⟩
  exact fun _ hz hgood => hz (m.cluster_of_spatial W φ i r hn hG hc₀ hN hl hb hc hv hp
    hs hS hu hgood)

end Critical.Shield.Method
