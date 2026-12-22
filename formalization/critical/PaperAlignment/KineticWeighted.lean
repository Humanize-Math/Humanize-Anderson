import PaperAlignment.KineticEnvelope
import Critical.AlarmTestingJoint
import Critical.AlarmMaskEvidence

/-! The principal matrix left by isotropic testing is fixed throughout the local limit. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance fixedFieldWeightedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} {x : Series v z} {α : ℝ} {a : RareWeightedProbeFamily}
theorem weighted_moved_cube (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : FixedLimit F v) (sp : Sparse W v z) (ha : 0 < α) (hα : α ≤ 1/4)
    {G : RareWeightedTestIndex → ℕ → ℝ}
    (hw : Weighted a (x.observed ha) G (fun j n => (v n).relative j))
    (hm : Matches a G (fun j => mul_pos ha (x.depth_pos j)) V) :
    ∀ d f, x.Moved d f V := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period sp.large (fun n => (hr n).high)
  obtain ⟨ρ,hρ,ht⟩ : ∃ ρ : ℕ → ℕ, ∃ hρ : StrictMono ρ, (x.sub hρ).Envelope ha V := by
    obtain ⟨ρ,T,hρ,hT⟩ := x.observe hr hp hj ha
    have hh := weighted_weak_error ((hw.sub hρ).weak hT)
      (fun j => mul_pos ha (x.depth_pos j))
      (fun j R Q i k => (hm j R Q i k).comp hρ.tendsto_atTop)
      (fun j => Real.sqrt_pos.mpr (x.depth_pos j)) (x.depth_upper hj)
      zero_lt_one (shrink_pos q) x.depth_lower (fun j =>
        (x.relative_limit hj j).comp hρ.tendsto_atTop)
    refine ⟨ρ,hρ,fun k => ?_⟩
    obtain ⟨D,p,hD,hk⟩ := hh k
    refine ⟨D,p,hD,fun j g hm hc N hN hgate ε hε => ?_⟩
    have hb := hk j g hm hc N hN hgate
    dsimp only at hb
    rw [Real.sq_sqrt (x.depth_pos j).le] at hb
    simp_rw [depth_sub,observed_sub]
    exact (((hT j k.asLp (rareContinuousCompactLp g hm hc)).sub_const _).norm.eventually
      (gt_mem_nhds (hb.trans_lt (lt_add_of_pos_right _ hε)))).mono fun _ he => he.le
  intro d f
  obtain ⟨σ,hσ,r,b,hh⟩ := envelope_moved ht (fun n => hr (ρ n)) (hj.comp hρ.tendsto_atTop)
    (hg.sub hρ) (sp.sub hρ) hα d f
  exact ⟨ρ ∘ σ,hρ.comp hσ,r,b,hh⟩


end Critical.Modes.Anisotropic
