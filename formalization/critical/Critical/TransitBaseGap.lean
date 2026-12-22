import Critical.TransitScaleGap


noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitBaseGapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


def BaseGap (u U J A : ℝ) : Prop :=
  ∀ᶠ i in Cutoff.approach u,
    |(q.plan i).base| ≤ q.L*Real.exp (2*i.length) →
    ∀ a : ℝ, |a| ≤ U →
      let b := (q.plan i).base
      let x := b+i.width*a
      let F := q.physicalMean φ W d B s m (q.radialChoice d B s) i.last i 1
      |x| ≤ q.L*Real.exp (2*i.length) → q.LastSegment φ W d B s m J A i x →
      |F b-F x| ≤ Real.sqrt (d.s.β/2)/4

theorem base_gap (hB : 0 < B) (norms : Collar.normalized m) (u U : ℝ)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B)
    (bounds : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) (|m.badRate|+12))
    (screens : Unbalanced.Screens W φ m q.L B (|m.badRate|+13))
    (hρ : 0 < ρ) (o : Half.Readings W φ m q.L B J A ρ f) :
    q.BaseGap φ W d B s m u U J A := by
  let scope := Half.Domain W φ m q.L B J A
  let mesh := q.radialChoice d B s
  have he : 0 < 2*d.s.β/1000 := by have := s.beta; positivity
  let C := 2*(2/d.s.β)^(1/4:ℝ)
  have hc : 0 < C := by unfold C; have := s.beta; positivity
  have hw := ((Cutoff.width_tendsto (u := u)).mul_const U).const_mul C
  rw [zero_mul,mul_zero] at hw
  have hh := (q.model φ (Seed.copy W 0)).diverges (u := u)
  filter_upwards [hh.eventually (q.off_slope φ W d B s m mesh scope hB norms bounds ρ (f+1) f),
    hh.eventually (q.check_segment φ W d B s m hs bounds screens hρ o),
    hw.eventually (ge_mem_nhds (div_pos (Real.sqrt_pos.mpr (half_pos s.beta)) (by norm_num : (0:ℝ) < 4))),
    Seed.sqrt_defect (u := u),Seed.defect he,terminal_corridor,
    Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    hh.eventually (scale_tendsto.eventually (eventually_ge_atTop 1))]
    with i h₀ h₁ ht hx hy hi hn hs'
  intro hb a ha b x F hmass hlast
  obtain ⟨hl,hu⟩ := i.dyadic hn
  let r := q.terminalPoint i x hi hmass
  have hp := h₁ i.last le_rfl (Nat.le_succ _) r hl hu.le b hb
    (q.short_terminal hi hmass hx) (hlast hi hmass)
  have hg : matrixCube r.G 0 := by
    intro l k
    change |(1 : KineticMatrix) l k - (1 : KineticMatrix) l k| ≤ 0
    rw [sub_self,abs_zero]
  have hδ : 0 < (10*s.δ)/256 := by have := s.pos; positivity
  have hc' : |r.i.y*Real.sqrt r.G.det/i.length-1| ≤ 2*d.s.β/1000 := by
    simpa only [r,terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one] using hy
  have hd := h₀ i.last le_rfl (Nat.le_succ _) r hl hu.le
    (fun l k => (hg l k).trans hδ.le) hc' hb le_rfl hg
    (by rw [mul_zero,zero_div]; exact div_nonneg (Real.rpow_nonneg (scale_pos i.last).le _) (by norm_num)) hp
  change 1 ≤ scale i.last at hs'
  have hh' : 1/4*(scale i.last)^(-ρ) ≤ 1 := by
    have hu' := Real.rpow_le_one_of_one_le_of_nonpos hs' (neg_nonpos.mpr hρ.le)
    linarith only [hu']
  refine (hd.close_value s.beta (scale_pos _) i.length_pos hu.le hh').trans ?_
  change C * |b+i.width*a-b| ≤ _
  rw [add_sub_cancel_left,abs_mul,abs_of_pos i.width_pos]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha i.width_pos.le) hc.le).trans ht

end Critical.Trajectory.Chart
