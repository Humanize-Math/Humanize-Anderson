import Critical.TransitWidths
import Critical.TransitCover

/-! A single stopped measurement at the longer observation time
controls all the earlier meshes at the undisplaced mass. -/

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitVaryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

open Alarm Alarm.Selection
variable {J A ρ : ℝ} {f : ℕ}


variable {R H : ℝ} {e : TailRange} {rates : FirstContact.Contact.Rates}

def Started (R : ℝ) {N : ℝ} (p : Record.Point N q.L) (j : ℕ) :=
  Half.One W φ m R (q.L+1) B (scale j) p.i p.c (p.i.y*Real.sqrt p.G.det/N-1)
    (matrixCube_of_upper p.symm p.cube)

theorem started_room
    (data : Tilt.Data W φ m q.L B J A rates e H) (hL : 2 ≤ q.L) (hj : 1 ≤ J)
    (hr : 0 < R) (hJ : Half.threshold φ q.L B R < J-1) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N q.L) (j : ℕ), N ≤ 2*scale j →
      q.ShortClock p → q.Started φ W d B s m R p j →
      |p.c|+1 ≤ q.L*Real.exp (2*N) ∧
      (∀ x : ℝ, |x-p.c| ≤ 1 → |x-1| < J*p.g^2/p.i.ε^2) ∧
      ∀ k, j ≤ k → RunsIn W φ (BeforeCap (m := m) P (4*R)) (q.L+1) B (scale k) p.i p.c
        (p.i.y*Real.sqrt p.G.det/N-1) (matrixCube_of_upper p.symm p.cube) := by
  obtain ⟨T,ht⟩ := data.seeds s.half
  filter_upwards [Half.unit_margin hj hL,eventually_ge_atTop T,
    Shield.fits s.half.setup m.half.width.B,eventually_ge_atTop (256:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))] with N hu h₁ h₂ h₃ h₄
  intro p j hM hclock h
  have hp := p.i.length_pos.trans_eq p.size.length
  have hb : 1/Real.sqrt N ≤ 1/16 :=
    one_div_le_one_div_of_le (by norm_num) (Real.le_sqrt_of_sq_le (by linarith only [h₃]))
  have h₀ := Seed.recorded_principal p (fun i j => (hclock.1 i j).trans hb)
  have he := (ht _ h₁ p.i p.size.length.ge (by linarith only [p.size.length,hp])
    p.size.strength).1
  have hf := h₂ p.i p.size.length.ge
  rw [← p.size.length] at h₄
  have hw := (Half.one_check m W φ hr hJ data.close p _ hM h₀ he hf h₄ h).1
  exact ⟨(hu p hw).1,(hu p hw).2,fun k hk =>
    Half.One.include_earlier hr data.close p _ hM h₀ he hf h (scale_mono hk)⟩

end Critical.Trajectory.Chart
