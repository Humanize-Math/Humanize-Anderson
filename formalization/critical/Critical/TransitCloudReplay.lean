import Critical.TransitCloudOpen
import Critical.ContactNoise

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
local instance transitCloudReplayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff)
  {n : ℝ} (r : Mesh q.setup N (micro L B i)) (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol)
  (hn : 0 < n) (j : ℕ)

local instance transitCloudReplayMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance transitCloudReplayBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

private theorem replicate {k : ℕ} (hk : k ≤ j) (u : Space Ω) :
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

theorem compact_law (J f : ℕ) (M : ℝ) :
    (Seed.product P : Measure (ℕ → Ω)).real {z | ¬ Cloud.CompactPast r
      (m.masksAt W φ i r d a hn c (restore W z)) j J f M} =
    (supply P).real {z | ¬ Cloud.CompactPast r
      (m.masksAt W φ i r d a hn c z) j J f M} := by
  let F := (m.replay r a j n).paint r hn (base i B c d j)
  let A := {z : Tape j | ¬ Cloud.CompactPast r (fun l => F.m l z) j J f M}
  have hm : Measurable (fun z : Tape j => fun l => F.m l z) :=
    measurable_pi_lambda _ F.meas
  have ha : MeasurableSet A := (Cloud.bad_open r j J f M).measurableSet.preimage hm
  let Y := m.data W φ i r j
  have he (z : Space Ω) : ¬ Cloud.CompactPast r (m.masksAt W φ i r d a hn c z) j J f M ↔
      Y z ∈ A := not_congr (Cloud.compact_congr r j J f M
        (fun l hl => (m.replicate W φ i r c d a hn j hl z).symm))
  rw [show {z | ¬ Cloud.CompactPast r (m.masksAt W φ i r d a hn c (restore W z)) j J f M} =
      (Y ∘ restore W) ⁻¹' A from Set.ext fun z => he (restore W z),
    show {z | ¬ Cloud.CompactPast r (m.masksAt W φ i r d a hn c z) j J f M} =
      Y ⁻¹' A from Set.ext he]
  have hy : Measurable Y := m.data_measurable W φ i r j
  have hy' : (Seed.product P : Measure (ℕ → Ω)).map (Y ∘ restore W) = (supply P).map Y :=
    m.restore_law W φ i r j
  rw [Measure.real,Measure.real,← Measure.map_apply (hy.comp (restore_measurable W)) ha,
    ← Measure.map_apply hy ha,hy']

end Critical.Shield.Method
