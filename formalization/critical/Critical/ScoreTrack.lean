import Critical.ScoreRefocus
import Critical.AlarmTestingSamples

/-! Exact identification with the physical marked and unmarked
observations before each insertion. -/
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

variable (h : v.p.Origin W φ L B) (x : Track v ω) (j : ℕ)

def actual (h : v.p.Origin W φ L B) (x : Track v ω) (j : ℕ) : Step (v.site.window ω) (10*q.setup.δ) where
  s := (x.level j).s
  d := (v.p.pre (v.j-j)).ref
  p := x.medium j
  kinetic := by
    intro u
    obtain ⟨G,hG,hk,_⟩ := h.reference (v.j-j)
    rw [hk,matrixKinetic_eq_heat]
    have he := anisotropy hG hG (by norm_num) u
    linarith only [norm_sub_norm_le ((matrixHeat G hG).D u) (bareDomainOperator 1 u),
      he,norm_nonneg (bareDomainOperator 1 u)]
  before := by
    intro u
    change Screen.form ((v.p.pre (v.j-j)).A ω) u ≤ _
    rw [←x.Hamiltonian]
    exact (x.level j).before u

theorem actual_ratio : (actual h x j).ratio = v.stamp j/v.time := by
  change (x.level j).s / v.time = _
  rw [x.stamp]

theorem actual_mark (ha : 0 < α) (f : EuclideanRealL2) :
    (actual h x j).mark ha.le f ^ 2 = v.markedAt j ha f ω := by
  unfold Visit.markedAt
  rw [x.heatAt j ha,v.inverseAt_eq j (x.stamp j) (x.medium j).step]
  rfl

theorem actual_cost (ha : 0 < α) (f : EuclideanRealL2) :
    (actual h x j).cost ha.le f =
    (v.stamp j/v.time) * ⟪v.observedAt j ha ω f,f⟫_ℝ := by
  have ht : 0 < v.time := v.p.r.pos _
  have hs : ⟪v.observedAt j ha ω f,f⟫_ℝ =
      v.time * (⟪(actual h x j).heat ha.le f,
        (x.medium j).effective ((actual h x j).heat ha.le f)⟫_ℂ).re := by
    rw [real_inner_comm,Visit.observedAt]
    change ⟪f,(v.site.window ω).view (v.time • v.heatAt j ha
      (v.effAt j ω (v.heatAt j ha ((v.site.window ω).view.adjoint f))))⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_left,real_inner_smul_right,real_pair,
      x.heatAt j ha,←terminalSmoothing_inner_symmetric]
    unfold Visit.effAt
    rw [v.inverseAt_eq j (x.stamp j) (x.medium j).step]
    rfl
  rw [hs,←mul_assoc,div_mul_cancel₀ _ ht.ne',← x.stamp]
  rfl

end Critical.Shield.Alarm.Selection

