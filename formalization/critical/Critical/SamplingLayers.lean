import Critical.SamplingCosts

/-! Simultaneous construction for all grids, sites, and Bernoulli
parameters. Only the original cutoff and the deterministic input
parameters are quantified before the threshold. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup)
open Collar


theorem certificates (hl : 0 ≤ L) (hb : 0 < B) (basis : m.ReadyBasis φ L B) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
    Record.Corridor i.length i →
    ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)) (j : ℕ), j < r.k →
    ∀ (c : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
    |c-1| ≤ L/i.ε^2 → Principal (matrixKinetic G hG) →
    m.MarginSites W φ i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j
      ((r.tiles j).region (q.R*N)) (q.A N (r.t (j+1))) q.δ := by
  obtain ⟨e⟩ := constants m (enlarge (m.separation φ L B))
  obtain ⟨T,ht⟩ := eventually_atTop.mp e.tuning
  filter_upwards [Collar.grid q m φ hl hb basis.power,Cube.uniform_grid_rank q.setup hl hb 6,
    eventually_ge_atTop (T+1)] with N hg hr hT
  intro i hi hu hs hn r j hj c G hG hm hk
  have he : T ≤ (⌊i.length⌋₊:ℝ) := by linarith only [hT,hi,Nat.lt_floor_add_one i.length]
  refine m.safe_cells W φ i r c hn j hG hl hb (hg i hi hu hs) basis hk hm hj e (ht _ he) ?_
  intro t x y
  let d := base i B c (matrixKinetic G hG) j
  let p := (m.replay r (matrixHeat G hG) j ⌊i.length⌋₊).paint r hn d
  exact hr i hi hn r j hj p d x t y

end Critical.Shield.Method
