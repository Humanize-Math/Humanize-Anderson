import Critical.AlarmMesh
import Critical.AlarmRaw

/-! The projection cutoff is at L⁻²⁰ times the observation radius.
If it precedes the initial radius, the macroscopic elapsed time tends
to zero. Hence the bare coefficient of the actual noise is the one
required by the selection theorem, also for the matrix clock. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {Z : Type} [MeasurableSpace Z] {β : ℝ} {s : Setup β} {m : Method s}
  {v : ℕ → Site Z m} {M : ℝ}

def Site.microscopic (p : Site Z m) :=
  p.i.length^(-20:ℝ) * Real.sqrt (p.r.t (p.j+1)) ≤ Real.sqrt p.τ

theorem Site.elapsed_le (p : Site Z m) (hj : p.j < p.r.k) (ht : 0 < p.τ)
    (h : p.microscopic) :
    elapsed p.i p.τ (p.r.t (p.j+1)) ∈
      Set.Icc (0:ℝ) (20*Real.log p.i.length/p.i.length) := by
  have hL := p.i.length_pos
  have hτ := Real.sqrt_pos.mpr ht
  have hw := Real.sqrt_pos.mpr (p.r.pos (p.j+1))
  have hl := Real.sqrt_le_sqrt (p.r.first _ hj)
  refine ⟨div_nonneg (Real.log_nonneg ((one_le_div hτ).mpr hl)) hL.le,?_⟩
  apply div_le_div_of_nonneg_right _ hL.le
  unfold Site.microscopic at h
  have hh := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hL _) hw) h
  rw [Real.log_mul (Real.rpow_pos_of_pos hL _).ne' hw.ne',Real.log_rpow hL] at hh
  rw [Real.log_div hw.ne' hτ.ne']
  linarith only [hh]

theorem elapsed_zero (hl : Tendsto (fun n => (v n).i.length) atTop atTop)
    (hj : ∀ n, (v n).j < (v n).r.k) (ht : ∀ n, 0 < (v n).τ)
    (h : ∀ᶠ n in atTop, (v n).microscopic) :
    Tendsto (fun n => elapsed (v n).i (v n).τ ((v n).r.t ((v n).j+1))) atTop (𝓝 0) := by
  have hu := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).const_mul 20)
  rw [mul_zero] at hu
  refine squeeze_zero' (h.mono fun n hn => ((v n).elapsed_le (hj n) (ht n) hn).1) ?_ hu
  filter_upwards [h] with n hn
  change _ ≤ 20 * (Real.log (v n).i.length/(v n).i.length)
  rw [← mul_div_assoc]
  exact ((v n).elapsed_le (hj n) (ht n) hn).2

theorem limit_strength (hl : Tendsto (fun n => (v n).i.length) atTop atTop)
    (hj : ∀ n, (v n).j < (v n).r.k) (ht : ∀ n, 0 < (v n).τ)
    (h : ∀ᶠ n in atTop, (v n).microscopic)
    (hm : Tendsto (fun n => (v n).margin) atTop (𝓝 M)) (hp : 0 < M)
    (G : ℕ → KineticMatrix) (hg : Tendsto G atTop (𝓝 1))
    (hx : ∀ n, (v n).x = (v n).i.y*Real.sqrt (G n).det/(v n).i.length - 1) :
    Tendsto (fun n => (v n).i.strength^2) atTop (𝓝 (variance M)) := by
  have he := hm.add (elapsed_zero hl hj ht h)
  have he' : Tendsto (fun n => 1+(v n).x) atTop (𝓝 M) := by
    simpa only [Site.margin,sub_add_cancel,add_zero] using he
  have hdet : Tendsto (fun n => Real.sqrt (G n).det) atTop (𝓝 1) := by
    have hc : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [Matrix.det_one,Real.sqrt_one,Function.comp_def] using
      (hc.tendsto _).comp hg
  have hu := (hdet.const_mul (2*Real.pi^2)).div he' hp.ne'
  rw [mul_one] at hu
  refine hu.congr' ?_
  filter_upwards [he'.eventually (lt_mem_nhds hp)] with n hn
  change 2*Real.pi^2*Real.sqrt (G n).det/(1+(v n).x) = (v n).i.strength^2
  rw [div_eq_iff (ne_of_gt hn),hx,Cutoff.y]
  have ha := (v n).i.coupling_pos
  have hb := (v n).i.length_pos
  field_simp
  ring

end Critical.Shield.Alarm

