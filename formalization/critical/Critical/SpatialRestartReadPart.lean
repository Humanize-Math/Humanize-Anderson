import Critical.SpatialRestartReadNoise
import Critical.TangentSlotDrive

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance restartTapePartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open scoped ContinuousMap
theorem saved_part
    (φ : UnitTorusMollifier) (i : Cutoff)
    {N τ : ℝ} {s : Setup β}
    (m : Method s) (r : Mesh s N τ) {j : ℕ} (hj : j < r.k) {U E : Set UnitTorus}
    {l : ℕ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} (hq : Tangent.SharedPrefix W l U μ)
    (hl : j < l)
    (hE : IsCompact E) (h : ∀ x ∈ E, Metric.closedBall x (m.padding φ i r j) ⊆ U) :
    ∀ᵐ z ∂μ, parts E (m.data W φ i r j (restore W z.1)) =
      parts E (m.data W φ i r j (restore W z.2)) := by
  letI := isCompact_iff_compactSpace.mp hE
  by_cases hn : Nonempty E
  · letI := hn
    let x := TopologicalSpace.denseSeq E
    let f (k : Fin (j+2)) (a : ℕ) := (m.probeAt φ k.val).test
      (scaleAt_pos i r k.val) (x a).val
    have hu (k : Fin (j+2)) (a : ℕ) :
        ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ U → f k a z = 0 := by
      have hh := (m.probeAt φ k.val).test_zero_outside_enlargedBall (scaleAt_pos i r k.val)
        (x a).val 0 (Metric.mem_closedBall_self (x := (x a).val) le_rfl)
      rw [zero_add] at hh
      exact hh.mono fun _ hy hz => hy (fun ht => hz (h _ (x a).property
        (Metric.closedBall_subset_closedBall (m.scaleAt_bound φ i r j hj k) ht)))
    choose p _ hev using fun k : Fin (j+2) => (m.probeAt φ k.val).exists_regionalSample_from_dense_probes
      (Seed.copy W k.val) (scaleAt_pos i r k.val) E
    have hh (k : Fin (j+2)) (a : ℕ) := hq.test k.val
      ((Nat.le_of_lt_succ k.isLt).trans hl) (u := f k a) (hu k a)
    have h₀ (k : Fin (j+2)) (z : ℕ → Ω) :
        m.data W φ i r j (restore W z) k =
        (m.probeAt φ k.val).sample (Seed.copy W k.val) (scaleAt i r k.val) z := by
      change m.entry W φ i r k.val (restore W z) = _
      rcases k with ⟨_|k,hk⟩
      · exact restore_field W φ i z
      · rfl
    filter_upwards [hq.left.quasiMeasurePreserving.ae (ae_all_iff.mpr hev),
      hq.right.quasiMeasurePreserving.ae (ae_all_iff.mpr hev),
      ae_all_iff.mpr fun k => ae_all_iff.mpr (hh k)] with z hz hz' hs
    funext k
    unfold parts
    rw [h₀ k z.1,h₀ k z.2]
    exact (hz k).symm.trans ((congrArg (p k) (funext (hs k))).trans (hz' k))
  filter_upwards with z
  exact funext fun _ => ContinuousMap.ext fun x => (hn ⟨x⟩).elim

end Critical.Shield.Alarm.OffBall
