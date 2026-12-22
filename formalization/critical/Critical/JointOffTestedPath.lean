import Critical.JointOffSuffix

/-! Any fixed weighted heat probe along an actual suffix. The only
probabilistic premise besides the earlier activation estimates is
the pre-improvement estimate for scalar point evaluations. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {L B T H J f z₁ c : ℝ}

theorem tested_path (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hH : 1 ≤ H) (hj : 0 ≤ J) :
    ∃ K D N₀ : ℝ, 0 < K ∧ 0 < D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : v.Retained) {R : ℝ} (d : Probe R T) {p l : ℕ} {a b η : ℝ},
        Segment r p l a b R H → SmallSegment r p l a b f z₁ c K →
        Real.exp b/R ≤ η → η ≤ 1 →
        (supply P).real {z | D*envelope v.p.i.length η 8 <
          |reading r d l b z - reading r d p a z|} ≤ Real.exp (-(J*v.p.i.length)) := by
  obtain ⟨K,C,N₁,hK,hC,h₁⟩ := prices W φ m h hl hb hz₁ hu ha hf htest hH
    (show 0 < J+1 by positivity)
  obtain ⟨D,hD,h₂⟩ := Suffix.total (μ := supply P) (add_pos hC hC) hH (stride_pos q.setup) J
  obtain ⟨N₂,hN⟩ := eventually_atTop.1 (h₂.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨K,D,max N₁ N₂,hK,hD,?_⟩
  intro s v ho hlen r R d p l a b η seg hsmall hη hu'
  obtain ⟨ht,hL⟩ := hN _ (le_of_max_le_right hlen)
  exact seg.sum hH hC hL (h₁ ho (le_of_max_le_left hlen) r d) hsmall
    (fun X Y => ht (seg.layout hH hL) X Y hη hu')

end Critical.Shield.Alarm.OffBall.Source
