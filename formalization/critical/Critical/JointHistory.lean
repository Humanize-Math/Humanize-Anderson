import Critical.JointCloud

/-! Single-history events for the mass direction. Both samples have
the same law on the common tape. Neither a joint concentration
inequality nor independence between the histories is required. -/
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

def OneHistory (c S D U : ℝ) (K : ℕ) (z : Space Ω) : Prop :=
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let n : ℝ := ⌊i.length⌋₊
  let F := m.masksAt W φ i r d a hn c z
  let Q := fun k => (m.live W φ i r B c d a hn k).start
  m.cloud r F n D K ∧
    ∀ k < r.k, m.sparseVolume r F n D (Ladder.leakage S (2*K)) U k ∧
      m.clean i r (n := n) a k (Q k) z ∧ m.spatial i r (sensorRef s.setup a) U k ((Q k).A z)

def RareHistory (c S D U : ℝ) (K : ℕ) : Prop :=
  (supply P).real {z | ¬ m.OneHistory W φ i r hn hG c S D U K z} ≤
    Real.exp (-m.badRate*N)/2

theorem two_histories {z : Space Ω} (hd : 1 ≤ D)
    (hc : m.OneHistory W φ i r hn hG c S D U K z)
    (hv : m.OneHistory W φ i r hn hG v S D U K z) :
    m.SpatialCluster W φ i r hn hG c v S D U (2*K) z := by
  refine ⟨m.no_chain r _ _ hn hd hv.1 hc.1,?_⟩
  intro k hk
  obtain ⟨f,f'⟩ := hv.2 k hk
  obtain ⟨g,g'⟩ := hc.2 k hk
  refine ⟨m.fraction_of_volume _ _ i r f g,?_⟩
  intro w hw
  rcases hw with rfl|rfl
  · exact g'
  exact f'

theorem history_rows (hc₀ : m.Compressed W φ (2*K) N)
    (hN : N ≤ i.length) (hl : 0 ≤ L) (hb : 0 < B)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    (hp : Principal (matrixKinetic G hG)) (hs : 0 < S) (hS : S ≤ N) (hu : 0 < U)
    (ha : Ladder.price (2*K) ≤ a) (hd : 1 ≤ D)
    (h : m.RareHistory W φ i r hn hG c S D U K)
    (h' : m.RareHistory W φ i r hn hG v S D U K) :
    m.RegularRows W φ i r hn hG c v S a := by
  apply m.spatial_rows W φ i r hn hG hc₀ hN hl hb hc hv hp hs hS hu ha (D := D)
  refine (measureReal_mono ?_).trans (((measureReal_union_le _ _).trans
    (add_le_add h h')).trans_eq (add_halves _))
  intro z hz
  by_cases hv' : m.OneHistory W φ i r hn hG v S D U K z
  · exact Or.inl fun hc' => hz (m.two_histories W φ i r hn hG hd hc' hv')
  exact Or.inr hv'

end Critical.Shield.Method
