import PaperAlignment.KineticMarks
import Critical.AlarmByMasks

/-! Resolve the earlier marks in the limiting metric of the original realization. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingIdentifiedBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) {x : Series v z} {f : H} {d : ℕ}

theorem solution_of_moved (b : x.Moved d f V)
    (hr : ∀ n, (v n).p.Origin W φ L B) (ha : Sparse W v z) (hg : CubeMatrices F v)
    {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Nonempty (PhysicalSolution h V (x.R d f) f hs) := by
  obtain ⟨ρ,hρ,_,_,⟨b⟩⟩ := b
  exact cube_local_solution h (b.localTests (fun n => hr (ρ n)) (ha.sub hρ)) (fun n => hr (ρ n))
    (hg.sub hρ) hs (ht.comp hρ.tendsto_atTop)

theorem identified_of_moved (hr : ∀ n, (v n).p.Origin W φ L B)
    (ha : Sparse W v z) (hg : CubeMatrices F v)
    (hm : ∀ d f, x.Moved d f V)
    (hy : Tendsto (fun n => (v n).j) atTop atTop →
      ∃ (ρ : ℕ → ℕ) (ht : StrictMono ρ), Nonempty ((x.sub ht).Marked J))
    (e : H) : IdentifiedRay h x V e J := by
  refine ⟨solution_of_moved h (hm _ _) hr ha hg zero_lt_one x.current,?_⟩
  intro hj η hη
  obtain ⟨ρ,hρ,⟨a⟩⟩ := hy hj
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period ha.large (fun n => (hr n).high)
  have ht : Tendsto (earlierMark h x e) atTop (𝓝 (a.μ * ‖e‖^2)) :=
    cube_limit h a (fun n => hr (ρ n)) (hj.comp hρ.tendsto_atTop)
      (hp.comp hρ.tendsto_atTop) (hg.sub hρ) e
  have he : a.μ * ‖e‖^2 < J * ‖e‖^2 + η :=
    (mul_le_mul_of_nonneg_right a.upper (sq_nonneg _)).trans_lt (lt_add_of_pos_right _ hη)
  exact ((ht.eventually (gt_mem_nhds he)).mono fun j hh =>
    ⟨solution_of_moved h (hm _ _) hr ha hg (x.positive j) (x.ratio hj j),hh⟩).frequently

end Critical.Modes.Anisotropic
