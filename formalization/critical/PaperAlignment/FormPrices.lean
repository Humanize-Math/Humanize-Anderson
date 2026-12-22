import Critical.AlarmFluxTests

/-! Keep the value of the limiting scalar and the smoothing parameter
when buying the countable tests for the marked operator. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {f z₁ c M α D u J A : ℝ}

theorem marks_exact (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (a : ∀ n, Scan.Base (v n)) (hstart : ∀ j, ∀ᶠ n in atTop, (a n).p ≤ (v n).j-j)
    (hw : Available v a) (t : Timing v) (hm : Average v hα u) (hu' : 0 ≤ u) (hu'' : u ≤ J) :
    ∃ d : Marks v M J, d.c = u ∧ d.α = α := by
  obtain ⟨D,_,hh⟩ := centered h hl hb hor hlen hmv hz₁ hu ha hf hp M hα h₁ h₂ a hstart hw
  obtain ⟨d⟩ := Direct.exists_list
  exact ⟨⟨d,α,hα,u,hu',hu'',fun i => tests t hα hm hh (d.probe i)⟩,rfl,rfl⟩

theorem cut_marks_exact (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (step : ∀ n, (v n).Retained) (t : Timing v) (hm : Average v hα u) (hu' : 0 ≤ u) (hu'' : u ≤ J) :
    ∃ d : Marks v M J, d.c = u ∧ d.α = α := by
  refine marks_exact h hl hb hor hlen hmv hz₁ hu ha hf hp M hα h₁ h₂
    (fun n => Base.grain (step n)) (grain_before step hlen t) ?_ t hm hu' hu''
  intro T hT
  obtain ⟨C,N,hC,hc⟩ := Mark.coarse W φ m h hl hb hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hlen.eventually_ge_atTop N] with n hn
  exact hc (hor n) hn (step n)

theorem raw_marks_exact (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hlen : Tendsto (length v) atTop atTop)
    (hmv : MovingProbes m) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < c) (hf : 0 < f)
    (hp : PointEstimates v f z₁ c) (M : ℝ) (hα : 0 < α) (h₁ : 1/8 ≤ α) (h₂ : α ≤ 1)
    (hA : 0 ≤ A) (hs : Boot.Size W φ L B A v)
    (step : ∀ n, (v n).site.microscopic) (t : Timing v)
    (hm : Average v hα u) (hu' : 0 ≤ u) (hu'' : u ≤ J) :
    ∃ d : Marks v M J, d.c = u ∧ d.α = α := by
  refine marks_exact h hl hb hor hlen hmv hz₁ hu ha hf hp M hα h₁ h₂
    (fun n => Base.micro (step n)) (fun _ => .of_forall fun _ => Nat.zero_le _) ?_ t hm hu' hu''
  intro T hT
  obtain ⟨C,N,hC,hc⟩ := Mark.fine W φ m h hl hb hA hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hlen.eventually_ge_atTop N,hs] with n hn he
  obtain ⟨_,h₀,h₁,h₂⟩ := he
  exact hc h₀ hn h₁ h₂ (step n)

end Critical.Shield.Alarm.OffBall.Source.Mark