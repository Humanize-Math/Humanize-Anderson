import Critical.TransitSteps

/-! Unbounded displacements. The line estimates for a returning
trajectory are stated in terms of the physical mean without the
fourth-root weight. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance transitSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)
  (scope : Alarm.Course (Space Ω) m → Prop)
  (align : ℕ → Record.Box → Record.Box → ℝ)

def ReturnLine (j l : ℕ) (b z : Record.Box) (F : ℝ → ℝ) (N x y C : ℝ) : Prop :=
  let ε := Real.exp (-(8*(2*q.massRate))*scale j)
  MassSlope F (d.s.β*scale l) N (C/7*scale j^(-q.η)) x y ∧
  |q.localMean φ W d B s m l b - F x| ≤ ε ∧
  |q.localMean φ W d B s m l z - F y| ≤ ε

def ReturnLines (i : Cutoff) (x : ℝ) (j : ℕ) (C : ℝ) : Prop :=
  let b := q.record i (q.plan i).base
  let z := q.record i x
  let p := q.point (j+1) (z (j+1))
  let y := q.align φ W d B s m (j+1) (b (j+1)) (z (j+1))
  let g := q.physicalMean φ W d B s m (q.radialChoice d B s)
  let pair := fun l => q.ReturnLine φ W d B s m j l (b l) (z l)
    (g l p.i p.G) (scale (j+1)) y p.c C
  pair j ∧ pair (j+1) ∧ (j+1 = i.last →
    q.ReturnLine φ W d B s m j (j+1) (b (j+1)) (z (j+1))
      (g (j+1) i 1) i.length (q.plan i).base x C)

variable {φ W q d B s m} {i : Cutoff} {x y N C : ℝ} {j l : ℕ}

theorem ReturnLine.segment {b z : Record.Box} {F : ℝ → ℝ}
    (h : q.ReturnLine φ W d B s m j l b z F N x y C)
    (hp : q.ExactAt φ W d B s m l b) (hz : q.ExactAt φ W d B s m l z)
    (hb : ReadingBudget d.s.β C q.massRate j) (hl : l ≤ j+1)
    (hc : 1 ≤ C) (hn : 1 ≤ scale j) :
    MarkedSegment F (d.s.β*scale l) N (C/7*scale j^(-q.η)) (C/8*Real.exp (-q.massRate*scale j))
      x y (b.reading (q.M l)) (z.reading (q.M l)) := by
  obtain ⟨hs,hx,hy⟩ := h
  unfold ExactAt unscaled at hp hz
  refine ⟨hs,hb l hl _ _ (Secant.single_switch hc hn ?_),
    hb l hl _ _ (Secant.single_switch hc hn ?_)⟩
  · rw [hp]
    exact hx
  rw [hz]
  exact hy

theorem ReturnLines.radii (h : q.ReturnLines φ W d B s m i x j C)
    (h₁ : ∀ l, j ≤ l → l ≤ j+1 → q.ExactAt φ W d B s m l (q.record i (q.plan i).base l))
    (h₂ : ∀ l, j ≤ l → l ≤ j+1 → q.ExactAt φ W d B s m l (q.record i x l))
    (hb : ReadingBudget d.s.β C q.massRate j) (hc : 1 ≤ C) (hn : 1 ≤ scale j) :
    q.TwoRadii (q.trackDirections φ W d B s m (q.radialChoice d B s) (q.align φ W d B s m))
      i x j (C/7*scale j^(-q.η)) (C/8*Real.exp (-q.massRate*scale j)) := by
  obtain ⟨hl,hu,ht⟩ := h
  have ha := h₁ (j+1) (Nat.le_succ j) le_rfl
  have hz := h₂ (j+1) (Nat.le_succ j) le_rfl
  exact ⟨q.align_bound φ W d B s m _ _ _,
    hl.segment (h₁ j le_rfl (Nat.le_succ j)) (h₂ j le_rfl (Nat.le_succ j))
      hb (Nat.le_succ j) hc hn,
    hu.segment ha hz hb le_rfl hc hn,fun he => (ht he).segment ha hz hb le_rfl hc hn⟩

end Critical.Trajectory.Chart
