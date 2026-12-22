import Critical.TransitLine

/-! The two successive observation radii use the very same
adjusted mass. Only at the last complete dyadic index is there
a third segment, starting at the physical cutoff. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance transitPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)
  (scope : Alarm.Course (Space Ω) m → Prop)
  (align : ℕ → Record.Box → Record.Box → ℝ)

def LinePair (i : Cutoff) (x : ℝ) (j : ℕ) (a : ℝ) (f : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let y := q.trackMass align i x (j+1)
  let pair := fun l => q.LineTest φ W d B s m scope (q.point (j+1) (z (j+1))) y l
    (p l) (z l) q.η (scale j) a f
  |y| ≤ q.L*Real.exp (2*scale (j+1)) ∧ pair j ∧ pair (j+1) ∧
  (j+1 = i.last → ∀ (hi : Record.Corridor i.length i)
      (hx : |x| ≤ q.L*Real.exp (2*i.length)),
    q.LineTest φ W d B s m scope (q.terminalPoint i x hi hx) (q.plan i).base (j+1)
      (p (j+1)) (z (j+1)) q.η (scale j) a f)

variable {φ W q d B s m scope align} {i : Cutoff} {x C a : ℝ} {j f : ℕ}

theorem LinePair.off (h : q.LinePair φ W d B s m scope align i x j a f)
    (hi : Record.Corridor i.length i) (hx : |x| ≤ q.L*Real.exp (2*i.length))
    (h₁ : ∀ l, j ≤ l → l ≤ j+1 → q.ExactAt φ W d B s m l (q.record i (q.plan i).base l))
    (h₂ : ∀ l, j ≤ l → l ≤ j+1 → q.ExactAt φ W d B s m l (q.record i x l))
    (hc : 1 ≤ C) (hn : 1 ≤ scale j) :
    q.OffAdjacent φ W d B s m (q.radialChoice d B s) scope align i x j C a f := by
  obtain ⟨hb,hl,hu,ht⟩ := h
  have ha := h₁ (j+1) (Nat.le_succ j) le_rfl
  have hz := h₂ (j+1) (Nat.le_succ j) le_rfl
  refine ⟨hb,LineTest.cross hl (h₁ j le_rfl (Nat.le_succ j))
    (h₂ j le_rfl (Nat.le_succ j)) hc hn,LineTest.cross hu ha hz hc hn,?_⟩
  intro he
  obtain ⟨h₃,h₄,h₅⟩ := ht he hi hx
  unfold ExactAt at ha hz
  refine ⟨fun _ _ => h₃,Secant.single_switch hc hn ?_,Secant.single_switch hc hn ?_⟩
  · rw [ha]
    exact h₄
  rw [hz]
  exact h₅

end Critical.Trajectory.Chart
