import Critical.TransitChord
import Critical.TransitGateChosen
import Critical.JointReset
import Critical.TransitHold
import Critical.JointScale

/-! The two-cutoff problem uses the same mass slope on the open
interval as the comparison with the central shot. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitJointCrossInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A : ℝ}



def IntervalTest (J A : ℝ) (a₀ : ℕ → Record.Box → Record.Box → ℝ) (p z : ℕ → Record.Box) (k l j : ℕ) : Prop :=
  let r := q.point k (z k)
  let x := a₀ k (p k) (z k)
  |x| ≤ q.L*Real.exp (2*scale k) ∧
  q.SafeMasses φ W d B s m J A r l (uIoo x r.c) ∧
  q.HeldMeans φ W d B s m r x l (p l) (z l) (scale j)

variable {q φ W d B s m}

private theorem broaden_interval {F : ℝ → ℝ} {r N x y η S K : ℝ}
    (h : MassSlope F r N (1/4*S^(-η)) x y) (hr : 0 < r) (hn : 0 < N) (hs : 0 < S)
    (hK : 1 ≤ K) : MassSlope F r N (K/4*S^(-η)) x y := by
  obtain ⟨hl,D,hd,hm⟩ := h
  refine ⟨hl,D,hd,hm.mono ?_⟩
  intro c hc he
  exact (hc he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hK]) (by positivity)) (by positivity))

theorem direct_cross (a₀ : ℕ → Record.Box → Record.Box → ℝ) (hσ : 0 < q.massRate)
    (hseg : ∀ᶠ j in atTop, q.EndSegments φ W d B s m J A j) :
    ∀ᶠ j in atTop, ∀ {p z : ℕ → Record.Box} {k l : ℕ} {K : ℝ}, j ≤ l → l ≤ k → k ≤ j+1 →
    1 ≤ K → q.ShortClock (q.point k (z k)) →
    q.IntervalTest φ W d B s m J A a₀ p z k l j →
    q.ExactAt φ W d B s m l (p l) → q.ExactAt φ W d B s m l (z l) →
    q.HeldCross (q.physicalDirections φ W d B s m (q.radialChoice d B s)
      a₀) p z k l (K/4*scale j^(-q.η)) K (scale j) q.massRate := by
  filter_upwards [hseg,Secant.held_mass_scale s.beta hσ,
    scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with j hj ht hn
  rintro p z k l K hl hk hu hK hc ⟨hx,hs,ha,hb⟩ hp hz
  have hh : scale k ≤ 2*scale l := by
    rw [mul_comm,← scale_succ]
    exact scale_mono (hu.trans (Nat.succ_le_succ hl))
  have hslope := hj l hl _ (scale_mono hk) hh _ hx hc hs
  have he := ht l (hk.trans hu)
  refine ⟨broaden_interval hslope (mul_pos s.beta (scale_pos _)) (scale_pos _)
    (scale_pos _) hK,?_,?_⟩
  · apply he _ _ _ (zero_le_one.trans hK)
    refine Secant.single_switch hK hn ?_
    unfold ExactAt at hp
    rw [← hp] at ha
    exact ha
  apply he _ _ _ (zero_le_one.trans hK)
  refine Secant.single_switch hK hn ?_
  unfold ExactAt at hz
  rw [← hz] at hb
  exact hb

end Critical.Trajectory.Chart
