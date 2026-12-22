import Critical.ScoreEscape

/-! Compactness of the scalar marked reading, and passage from
estimates on growing finite rectangles to iterated limits. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {α : ℝ}

namespace Spot
variable {a : ℕ → Spot W φ q L B} {J : ℝ} {ha : 0 < α}
  {l : Direct.List} {E : ℕ → ℕ → ℝ} {u : ℕ → ℝ}

structure Sampled (a : ℕ → Spot W φ q L B) (ha : 0 < α) (l : Direct.List)
    (E : ℕ → ℕ → ℝ) (u : ℕ → ℝ) : Prop where
  small : ∀ i, Tendsto (E i) atTop (𝓝 0)
  price : ∀ (i j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    |(a n).marks ha (l.probe i).asLp j - u n*‖(l.probe i).asLp‖^2| ≤ E i j + ε ∧
    (a n).observation ha (l.probe i).asLp j ≤ E i j + ε

namespace Sampled

theorem sub (x : Sampled a ha l E u) {ρ : ℕ → ℕ} (h : StrictMono ρ) :
    Sampled (a ∘ ρ) ha l E (u ∘ ρ) := by
  refine ⟨x.small,?_⟩
  intro i j ε hε
  filter_upwards [h.tendsto_atTop.eventually (x.price i j ε hε)] with n hn
  exact hn

theorem known (x : Sampled a ha l E u) {c γ : ℝ} (hc : c ∈ Icc (0:ℝ) J)
    (hu : Tendsto u atTop (𝓝 c)) (hg : 0 < γ)
    (hγ : Tendsto (fun n => (a n).v.phase) atTop (𝓝 γ)) : Nonempty (Readings a J) := by
  refine ⟨⟨γ,hg,hγ,l,α,ha,c,hc.1,hc.2,?_,?_⟩⟩
  · intro i
    apply rareIteratedLimit_tendsto_iff.mpr
    intro ε hε
    have hh : 0 < ε/3 := by positivity
    filter_upwards [(x.small i).eventually (gt_mem_nhds hh)] with j hj
    filter_upwards [x.price i j _ hh,
      Metric.tendsto_nhds.mp (hu.mul_const (‖(l.probe i).asLp‖^2)) (ε/3) hh] with n hn h
    refine (dist_triangle _ (u n * ‖(l.probe i).asLp‖^2) _).trans_lt ?_
    rw [Real.dist_eq]
    exact (add_le_add hn.1 h.le).trans_lt (by linarith only [hj])
  · intro i ε hε
    apply Filter.eventually_curry_iff.mpr
    filter_upwards [(x.small i).eventually (gt_mem_nhds (half_pos hε))] with j hj
    filter_upwards [x.price i j _ (half_pos hε)] with n hn
    exact hn.2.trans (by linarith only [hj])

theorem tests (x : Sampled a ha l E u) (hu : ∀ n, u n ∈ Icc (0:ℝ) J) :
    EarlierTests a J := by
  intro ρ hρ _
  obtain ⟨γ,hγ,t,ht,hg⟩ := isCompact_Icc.tendsto_subseq (fun n => (a (ρ n)).v.phase_mem)
  obtain ⟨c,hc,r,hr,he⟩ := isCompact_Icc.tendsto_subseq (fun n => hu (ρ (t n)))
  have hp := (one_div_pos.mpr (add_pos zero_lt_one q.setup.ratio)).trans_le hγ.1
  refine ⟨t ∘ r, ht.comp hr,?_⟩
  exact (x.sub (hρ.comp (ht.comp hr))).known hc he hp (hg.comp hr.tendsto_atTop)

end Sampled
end Spot
end Critical.Shield.Alarm.Selection

