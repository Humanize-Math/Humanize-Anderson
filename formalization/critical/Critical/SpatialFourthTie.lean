import Critical.SpatialFourthBoth
import Critical.SpatialFourthMeasured

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
local instance spatialFourthTieInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff)
  {n : ℝ} (r : Mesh q.setup N (micro L B i)) (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol)
  (hn : 0 < n) (j : ℕ)

local instance spatialFourthTieMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthTieBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

private theorem reproduce {k : ℕ} (hk : k ≤ j) (u : Space Ω) :
    ((m.replay r a j n).paint r hn (base i B c d j)).m k (m.data W φ i r j u) =
      m.masksAt W φ i r d a hn c u k := by
  let v := m.data W φ i r j u
  let p := m.startAt i r B c d a hn j k
  let b := m.prior W r a hn (original W φ i B c d) k
  have hh : (m.test r a n k p).F v = (m.test r a n k b).F u := by
    have he : p.A v = b.A u := m.same_start W φ i r B c d a hn j k hk u
    funext y
    simp only [test,Frozen.guarded,Probes.run,he]
  rw [masksAt,decisionAt,Rule.equation,Rule.equation]
  ext z
  change ψ ((m.test r a n k p).smooth m.d _ v z + j₀ (jitter r j n k (m.data W φ i r j u) z)) =
    ψ ((m.test r a n k b).smooth m.d _ u z + j₀ (m.input W r n k u z))
  rw [m.jitter_data W φ i r j hk,Choice.smooth,Choice.smooth]
  simp only [hh]


theorem sampled_layout [StandardBorelSpace Ω] [Nonempty Ω]
    {num : ℕ} {D C Q : ℝ} (h : (supply P).real {z | ¬ GoodLayout r
      (m.masksAt W φ i r d a hn c z) j num D C} ≤ Q) :
    ∃ B, MeasurableSet B ∧ (Seed.product P : Measure (ℕ → Ω)).real B ≤ Q ∧
      ∀ z ∉ B, ∃ F, GoodLayout r F j num D C ∧
        ∀ l < j, F l = m.masksAt W φ i r d a hn c (restore W z) l := by
  let S := {z | ¬ GoodLayout r (m.masksAt W φ i r d a hn c z) j num D C}
  have ht := m.data_measurable W φ i r j
  have he := m.restore_law W φ i r j
  obtain ⟨B',hB,hp,hb⟩ := Tangent.Cylindrical.record_fibres ht
    (ht.comp (restore_measurable W)) he (measurableSet_toMeasurable (supply P) S)
  refine ⟨B',hB,hp.trans ?_,?_⟩
  · rw [Measure.real,measure_toMeasurable]
    exact h
  intro z hz
  obtain ⟨u,hu,he⟩ := hb z hz
  have hs : u ∉ S := fun h => hu (subset_toMeasurable _ _ h)
  refine ⟨m.masksAt W φ i r d a hn c u,not_not.mp hs,?_⟩
  intro l hl
  have he' : m.data W φ i r j u = m.data W φ i r j (restore W z) := he
  rw [← m.reproduce W φ i r c d a hn j hl.le u,
    ← m.reproduce W φ i r c d a hn j hl.le (restore W z),he']

end Critical.Shield.Method
