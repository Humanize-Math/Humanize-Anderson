import Critical.TransitEndGain
import Critical.TransitSide
import Critical.TransitSlope

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitEndSegmentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)


open Alarm Trajectory.FirstContact
variable {J A R : ℝ} {e : TailRange} {rates : Contact.Rates}

private theorem slope_budget {δ β ρ : ℝ} (hd : 0 < δ) (hb : 0 < β) (hr : ρ < 1/2) :
    ∀ᶠ S : ℝ in atTop,
      1/Real.sqrt S ≤ 10*δ/256 ∧ 1/Real.sqrt S ≤ 2*β/1000 ∧
      512*(1/Real.sqrt S)/(5*δ)^3 ≤ S^(-ρ)/16 := by
  have he := tendsto_rpow_atTop (sub_pos.mpr hr)
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    simpa only [Real.sqrt_eq_rpow,show Real.sqrt = (fun t : ℝ => t^(1/2:ℝ)) from
      funext Real.sqrt_eq_rpow] using tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
  have ht := tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hsqrt
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : 0 < 10*δ/256)),
    ht.eventually (ge_mem_nhds (by positivity : 0 < 2*β/1000)),eventually_gt_atTop (0:ℝ),
    he.eventually_ge_atTop (16*512/(5*δ)^3)] with S h₁ h₂ hs h₃
  refine ⟨h₁,h₂,?_⟩
  rw [sub_eq_add_neg,Real.rpow_add hs,← Real.sqrt_eq_rpow] at h₃
  rw [show 512*(1/Real.sqrt S)/(5*δ)^3 = (512/(5*δ)^3)/Real.sqrt S by ring,
    div_le_iff₀ (Real.sqrt_pos.mpr hs)]
  rw [mul_div_assoc] at h₃
  linarith only [h₃]


def EndSegments (J A : ℝ) (j : ℕ) : Prop :=
  ∀ l : ℕ, j ≤ l → ∀ {N : ℝ} (p : Record.Point N q.L),
    scale l ≤ N → N ≤ 2*scale l → ∀ x : ℝ, |x| ≤ q.L*Real.exp (2*N) →
    q.ShortClock p → q.SafeMasses φ W d B s m J A p l (uIoo x p.c) →
    MassSlope (q.physicalMean φ W d B s m (q.radialChoice d B s) l p.i p.G)
      (d.s.β*scale l) N ((1:ℝ)/4*scale j^(-q.η)) x p.c

theorem end_segments [StandardBorelSpace Ω] [Nonempty Ω] (hB : 0 < B) (norms : Collar.normalized m)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β q.L B)
    (data : Tilt.Data W φ m q.L B J A rates e (|m.badRate|+12))
    (hη : 0 < q.η) (hr : q.η < 1/512) :
    ∀ᶠ j in atTop, q.EndSegments φ W d B s m J A j := by
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (q.short_probes φ W d B s m hs J A)
  have ys := Half.range data.peel data.seeds data.close data.high
  filter_upwards [q.measured_slope φ W d B s m (q.radialChoice d B s) hB norms data.bounds ys hη hr,
    eventually_ge_atTop j₀,scale_tendsto.eventually
      (slope_budget s.pos s.beta (by linarith only [hr] : q.η < 1/2))] with j hj hj₀ hb
  intro l hl N p h₁ h₂ x hx hu hh
  have ha := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (scale_pos j))
    (Real.sqrt_le_sqrt ((scale_mono hl).trans h₁))
  have hg : matrixCube p.G (1/Real.sqrt (scale j)) := fun i k => (hu.1 i k).trans ha
  have hs₀ := scale_pos j
  exact hj l hl p h₁ h₂ (fun i k => (hg i k).trans hb.1) hu.2
    (hu.2.trans (ha.trans hb.2.1)) hx (by positivity) hg hb.2.2
    (h₀ l (hj₀.trans hl) p h₁ h₂ hu _ (fun _ hc => within_mass p hx hc) hh)

theorem broaden {F : ℝ → ℝ} {r N x y η S : ℝ}
    (h : MassSlope F r N (1/4*S^(-η)) x y) (hr : 0 < r) (hn : 0 < N) (hs : 0 < S) :
    MassSlope F r N (7/7*S^(-η)) x y := by
  obtain ⟨hl,D,hd,hm⟩ := h
  refine ⟨hl,D,hd,hm.mono ?_⟩
  intro c hc he
  exact (hc he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))

end Critical.Trajectory.Chart

