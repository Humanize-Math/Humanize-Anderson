import Critical.SeedWork
import Critical.MaskGeometry

/-! The estimates at a site now concern the actual two pre-insertion
tests and a single-site integral. They involve neither a choice of
amplitudes nor a partition or a kernel bound. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {β N τ n : ℝ} {s : Setup β}
  {q : Seed.Plan β} (m : Method q.setup)
  (φ : UnitTorusMollifier) (L B : ℝ) (i : Cutoff) (c x : ℝ)
  {G : KineticMatrix} (hG : matrixCube G (1/8))

def law (P : ProbabilityMeasure Ω) := normalProduct (Seed.product P)

def Trials (q : Seed.Plan β) (m : Method q.setup)
    (L B N : ℝ) (i : Cutoff) (c x : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)) : Prop :=
  ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
    let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
    let a := matrixHeat G hG
    let f := m.rule W r a ⌊i.length⌋₊
    ∀ j < r.k,
      let l := (f.flow r hn d).layer d j
      let z := ((f.paint r hn d).masks r).cell j
      (∀ u : Fin (r.tiles j).n, (law P : Measure (Space Ω)).real
        {ω | m.alarm r a ⌊i.length⌋₊ j l.start ((r.tiles j).center u) ω} ≤
          deviation i x (micro L B i) (r.t (j+1))) ∧
      Seed.Local (law P : Measure (Space Ω)) l z ((r.tiles j).region (q.R*N))
        (q.A N (r.t (j+1))) q.δ ((r.t (j+1))^2*Real.exp (-N))

variable {W m φ L B i c x hG}

theorem Trials.tested (h : Trials W φ q m L B N i c x hG)
    (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B) :
    Tested (law P : Measure (Space Ω)) q L B N i x
      (sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)) (matrixHeat G hG) := by
  intro hn r
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := m.rule W r a ⌊i.length⌋₊
  refine ⟨f.paint r hn d,?_,?_⟩
  · exact m.geometry W r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _)
  · intro j hj
    obtain ⟨ha,hb⟩ := h hn r j hj
    exact ⟨fun u => (measureReal_mono (m.alarms W r a hn d j u)).trans (ha u),hb⟩

end Critical.Shield
