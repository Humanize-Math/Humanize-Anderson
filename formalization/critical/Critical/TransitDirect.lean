import Critical.TransitMeters
import Critical.TransitShot

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitDirectInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}

private theorem budget {δ β ρ : ℝ} (hd : 0 < δ) (hb : 0 < β) (hr : ρ < 1/2) :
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

theorem check_mass
    (bounds : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) (|m.badRate|+12))
    (screens : Unbalanced.Screens W φ m q.L B (|m.badRate|+13))
    (hρ : 0 < ρ) (o : Half.Readings W φ m q.L B J A ρ f) :
    ∀ᶠ j in atTop, ∀ l : ℕ, j ≤ l → l ≤ j+1 → ∀ {N : ℝ} (p : Record.Point N q.L),
      scale l ≤ N → N ≤ 2*scale l → ∀ x : ℝ, |x| ≤ q.L*Real.exp (2*N) →
      |p.i.y*Real.sqrt p.G.det/N-1| ≤ 1/Real.sqrt N →
      q.ProbesAlong φ W d B s m (Half.Domain W φ m q.L B J A) p l (uIoo x p.c) →
      q.Probed φ W d B s m (q.radialChoice d B s) (Half.Domain W φ m q.L B J A)
        p l x ρ (scale j) (f+1) f := by
  filter_upwards [scale_tendsto.eventually (q.testing_courses φ W d B s m bounds screens hρ o)]
    with j h₀
  intro l hj hl N p h₁ h₂ x hx he h
  exact ((h.typical he).segment (q.radialChoice d B s) h₀ hj hl h₁ h₂ hx).widen (fun _ hu => hu.1)

theorem check_align (hB : 0 < B) (norms : Collar.normalized m)
    (bounds : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) (|m.badRate|+12))
    (screens : Unbalanced.Screens W φ m q.L B (|m.badRate|+13))
    (hρ : 0 < ρ) (hρ' : ρ < 1/2) (o : Half.Readings W φ m q.L B J A ρ f) :
    ∀ᶠ j in atTop, ∀ k : ℕ, j ≤ k → k ≤ j+1 → ∀ p z : Record.Box,
    let r := q.point k z
    let scope := Half.Domain W φ m q.L B J A
    let y := q.align φ W d B s m k p z
    matrixCube r.G (1/Real.sqrt (scale k)) →
    |r.i.y*Real.sqrt r.G.det/scale k-1| ≤ 1/Real.sqrt (scale k) →
    ∀ t : ℝ, 0 ≤ t → |r.c|+t ≤ q.L*Real.exp (2*scale k) →
    |q.localMean φ W d B s m k z - q.localMean φ W d B s m k p| ≤ t/2 →
    (q.Same k p z → q.ProbesAlong φ W d B s m scope r k (uIoo (q.point k p).c r.c)) →
    (¬ q.Same k p z → q.ProbesAlong φ W d B s m scope r k (Ioo (r.c-t) (r.c+t))) →
    |y-r.c| ≤ t ∧ q.physicalMean φ W d B s m (q.radialChoice d B s) k r.i r.G y =
      q.localMean φ W d B s m k p ∧
    q.LineTest φ W d B s m scope r y k p z ρ (scale j) (f+1) f := by
  let scope := Half.Domain W φ m q.L B J A
  let mesh := q.radialChoice d B s
  filter_upwards [q.align_shot φ W d B s m scope hB norms bounds hρ (f+1) f,
    scale_tendsto.eventually (q.testing_courses φ W d B s m bounds screens hρ o),
    scale_tendsto.eventually (budget s.pos s.beta hρ')] with j hs ht hp
  intro k hj hk p z r scope' y hG he t h₁ h₂ h₃ h₄ h₅
  have h₀ := scale_pos k
  have hr : scale k ≤ 2*scale k := by linarith only [h₀]
  have hw : 1 ≤ (scale k/(d.s.β*scale k))^(1/4:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ (mul_pos s.beta h₀),one_mul]
    exact mul_le_of_le_one_left h₀.le s.short
  have hε := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (scale_pos j))
    (Real.sqrt_le_sqrt (scale_mono hj))
  have hg : matrixCube r.G (1/Real.sqrt (scale j)) := fun i k => (hG i k).trans hε
  refine hs k hj hk p z (fun i k => (hg i k).trans hp.1)
    (he.trans (hε.trans hp.2.1)) h₁ h₂ (by positivity) hg hp.2.2
    (h₃.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left h₁ hw) (by norm_num))) ?_ ?_
  · intro hsame
    exact (((h₄ hsame).typical he).segment mesh ht hj hk le_rfl hr
      (q.point k p).mass).widen (fun _ hu => hu.1)
  intro hne
  exact (((h₅ hne).typical he).around mesh ht hj hk le_rfl hr h₁ h₂).widen (fun _ hu => hu.1)

end Critical.Trajectory.Chart
