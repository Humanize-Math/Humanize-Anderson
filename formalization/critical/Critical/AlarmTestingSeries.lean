import Critical.AlarmTestingWeights

/-! Identification of a moving solution using only the weighted
countable projected tests on the physical intervals. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


def Visit.relative (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) :=
  Real.sqrt (b.p.r.t (b.j-j+1)/b.time)

namespace Series
variable {x : Series v z} {α : ℝ} {a : RareWeightedProbeFamily}

theorem relative_limit (x : Series v z) (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (j : ℕ) :
    Tendsto (fun n => (v n).relative j) atTop (𝓝 (Real.sqrt (x.depth j))) := by
  refine (x.depth_limit hj j).sqrt.congr' (.of_forall fun n => ?_)
  cases j with
  | zero => rfl
  | succ i =>
    change Real.sqrt (((x.track n).past i).s/(v n).time) = _
    rw [(x.track n).time]
    rfl

theorem depth_upper (x : Series v z) (hj : Tendsto (fun n => (v n).j) atTop atTop) (j : ℕ) :
    Real.sqrt (x.depth j) ≤ 1 := by
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
  rw [one_pow]
  exact le_of_tendsto (x.depth_limit hj j) (.of_forall fun n =>
    (div_le_one (windows v z n).pos).mpr ((x.track n).prior j))

theorem depth_lower (x : Series v z) (j : ℕ) : 1*shrink q^j ≤ Real.sqrt (x.depth j) := by
  rw [one_mul]
  cases j with
  | zero => simp [depth]
  | succ i =>
    have hα : 1/(1+q.setup.g) ≤ x.α :=
      ge_of_tendsto x.phase (.of_forall fun n => (v n).phase_mem.1)
    have hq := add_pos zero_lt_one q.setup.ratio
    rw [one_div] at hα
    apply Real.le_sqrt_of_sq_le
    rw [depth,scale,← pow_mul,Nat.mul_comm (i+1),pow_mul,shrink_sq,pow_succ',
      inv_pow,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hα (by positivity)

theorem weighted_moved (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : Matrices v) (sp : Sparse W v z) (ha : 0 < α) (hα : α ≤ 1/4)
    {G : RareWeightedTestIndex → ℕ → ℝ}
    (hw : Weighted a (x.observed ha) G (fun j n => (v n).relative j))
    (hm : Matches a G (fun j => mul_pos ha (x.depth_pos j)) h) :
    ∀ d f, x.Moved d f h := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period sp.large (fun n => (hr n).high)
  obtain ⟨ρ,hρ,ht⟩ : ∃ ρ : ℕ → ℕ, ∃ hρ : StrictMono ρ, (x.sub hρ).Envelope ha h := by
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
  obtain ⟨σ,hσ,r,b,hh⟩ := ht.moved (fun n => hr (ρ n)) (hj.comp hρ.tendsto_atTop)
    (hg.sub hρ) (sp.sub hρ) hα d f
  exact ⟨ρ ∘ σ,hρ.comp hσ,r,b,hh⟩

end Series
end Critical.Shield.Alarm

