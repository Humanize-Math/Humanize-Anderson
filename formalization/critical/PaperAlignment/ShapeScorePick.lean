import PaperAlignment.ShapeScoreVisit
import PaperAlignment.ShapeAlarmScore

noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segPickOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}



open PointCut.Look (OnSegment)
open TwoLoop.Return.FinitePart (segment)
variable {χ : ℕ → UnitTorusMollifier} {ψ : UnitTorusMollifier} {κ : ℝ}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True)}


theorem vary_pick {e' : TailRange}
    (h : ∀ J κ : ℝ, SegmentPrefixControl W φ ψ q m L B J κ rates e)
    (hh : ∀ J κ : ℝ, SegmentPeelControl W φ ψ q m L B J κ rates e')
    (hB : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    (hK : 1 < (β/6)^(1/4:ℝ)*K)
    {F : ℝ → Probes} (hr : SegmentReturns W φ ψ m L B J T κ F) (i : ℕ) :
    ∃ t : ℝ, ∃ ht : t ∈ Icc (0:ℝ) 1, ∃ b, VaryChosen W (segment φ ψ t ht) m L B K T e i F b := by
  choose t ht w hn ha hi using hr
  let ξ (n : ℕ) := segment φ ψ (t n) (ht n)
  have hξ : OnSegment ξ φ ψ := fun n => ⟨t n,ht n,rfl⟩
  let v (n : ℕ) : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨(w n).p,trivial,(w n).j,(w n).inside,(w n).u,(w n).past⟩
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have ho (n) : CappedRecord W q m L B J κ (ξ n) (v n).p (v n).j := (ha n).1
  have hf := SelectionBounds.vary_zero_mode (h J κ) (hh J κ) hB pr mv hK hξ hl ho
  have he := ((h J κ).capped hξ hl ho (i+1) (by positivity)).and
    ((vary_first_small (h J κ) hξ hl ho).and ((vary_initial_small hl (fun n => (ho n).1)).and
    ((hl.eventually_ge_atTop (m.width.B / m.C + 1)).and (hl.eventually_ge_atTop i))))
  obtain ⟨n,hz,hp,ht',hu,hg',hi'⟩ := (hf.and_eventually he).exists
  refine ⟨t n,ht n,v n,(ho n).1.origin,hi',hz,hi n,(ha n).2,hu,ht',?_,hp⟩
  obtain ⟨G,hG,hg,hα,_⟩ := (ho n).1.wide.matrix
  refine ⟨fun _ => ⟨G,hG,hg,hα⟩,le_rfl,?_⟩
  intro z
  have hc : m.width.B ≤ m.C * (⌊(v n).p.i.length⌋₊:ℝ) := by
    rw [mul_comm m.C,←div_le_iff₀ m.size]
    change m.width.B / m.C + 1 ≤ (v n).p.i.length at hg'
    linarith only [hg',Nat.lt_floor_add_one (v n).p.i.length]
  exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

end Critical.Shield.Alarm.Selection
