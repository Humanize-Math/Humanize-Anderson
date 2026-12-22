import Critical.AlarmMassProfile
import Critical.AlarmMassScale

/-! Running variance at the L⁻²⁰ cut. The coefficient uses the frozen
determinant, and the margin at the observation time differs from the
clock of the last retained field by precisely 20 log L / L. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology

set_option maxHeartbeats 850000

section General

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} {b : ℕ → Visit μ valid} {M : ℝ}

/-- The integrated errors are evaluated directly on the moving profile.
There is no lower bound for its variance among the assumptions. -/
def MassData (step : ∀ n, (b n).Retained) : Prop :=
  ∃ (G : ℕ → KineticMatrix) (e : ℕ → ℝ),
    Tendsto G atTop (𝓝 1) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, (b n).p.x = (b n).p.i.y*Real.sqrt (G n).det/length b n - 1 ∧
      ∃ d : (step n).Dynamics (coefficient (G n)), length b n*d.run.total ≤ e n

namespace Visit.Retained

theorem shift (r : v.Retained) :
    (r.logRadius (r.k+1)-r.logRadius 0)/v.p.i.length =
      elapsed v.p.i v.p.τ v.time - 20*Real.log v.p.i.length/v.p.i.length := by
  have ht : 0 < v.time := v.p.r.pos _
  have hb : 0 < v.p.τ := v.p.r.start ▸ v.p.r.pos 0
  have hl := v.p.i.length_pos
  rw [r.log_first,r.log_last,Visit.cut,Real.sqrt_sq (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hl,elapsed,
    Real.log_div (by positivity) (by positivity)]
  ring

theorem scaled {r : v.Retained} {G : KineticMatrix} {e : ℝ}
    (d : r.Dynamics (coefficient G)) (hG : 2 ≤ coefficient G)
    (hx : v.p.x = v.p.i.y*Real.sqrt G.det/v.p.i.length-1)
    (hu : v.p.x ≤ 1) (he : v.p.i.length*d.run.total ≤ e) (hs : e ≤ 1/2) :
    |coefficient G/(v.p.i.length *
      ProbabilityTheory.variance (Kernel.constant r.effective) μ) -
      (v.site.margin + 20*Real.log v.p.i.length/v.p.i.length)| ≤ 4*coefficient G*e := by
  let i := v.p.i
  have hl := i.length_pos
  have hp := i.coupling_pos
  have hc : coefficient G / i.strength^2 = 1 + v.p.x := by
    change v.p.x = i.y*Real.sqrt G.det/i.length-1 at hx
    rw [hx,coefficient,Cutoff.y]
    field_simp
    ring
  have hg : 1 ≤ i.length * (i.strength^2/i.length) := by
    rw [mul_div_cancel₀ _ hl.ne']
    have hh := (div_le_iff₀ (sq_pos_of_pos hp)).mp
      (hc.trans_le (show 1 + v.p.x ≤ 2 by linarith only [hu]))
    linarith only [hG,hh]
  have hw := d.run.scaled (by linarith only [hG]) hl hg he hs
  change |coefficient G / (i.length * r.profile (r.k+1) (r.logRadius (r.k+1))) -
    (coefficient G/(i.strength^2/i.length)/i.length -
      (r.logRadius (r.k+1)-r.logRadius 0)/i.length)| ≤ _ at hw
  have hq : coefficient G/(i.strength^2/i.length)/i.length = 1+v.p.x := by
    rw [← hc]
    field_simp
    ring
  rw [r.final_profile _ (Nat.le_succ _),hq,r.shift,show 1 + v.p.x -
      (elapsed v.p.i v.p.τ v.time - 20*Real.log v.p.i.length/v.p.i.length) =
      1+v.p.x-elapsed v.p.i v.p.τ v.time + 20*Real.log v.p.i.length/v.p.i.length by ring] at hw
  exact hw

theorem from_data (step : ∀ n, (b n).Retained)
    (hu : ∀ n, (b n).p.x ≤ 1) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hp : 0 < M) (d : MassData step) :
    Tendsto (fun n => length b n *
      ProbabilityTheory.variance (Kernel.constant (step n).effective) μ) atTop (𝓝 (variance M)) := by
  obtain ⟨G,e,hG,he,hd⟩ := d
  have hc : Tendsto (fun n => coefficient (G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have hh : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((hh.tendsto _).comp hG).const_mul (2*Real.pi^2))
  have hs : Tendsto (fun n => 20*Real.log (length b n)/length b n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_div_assoc,mul_zero] using
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).const_mul 20)
  have hm' := hm.add hs
  rw [add_zero] at hm'
  have hg : 2 < 2*Real.pi^2 := by nlinarith only [Real.two_le_pi]
  refine Mass.limit (by positivity) hp hc hm' he ?_
  filter_upwards [hd,hc.eventually (lt_mem_nhds hg),he.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))] with n hn hn' hen
  obtain ⟨hx,d,hu'⟩ := hn
  exact scaled d (le_of_lt hn') hx (hu n) hu' (le_of_lt hen)

end Visit.Retained
end General

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {M : ℝ}

theorem Visit.Retained.mass (step : ∀ n, (b n).Retained)
    (h : ∀ n, (b n).p.Origin W φ L B) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hp : 0 < M) (d : MassData step) :
    Tendsto (fun n => length b n * ProbabilityTheory.variance
      (Kernel.constant (step n).effective) (law P : Measure (Space Ω))) atTop (𝓝 (variance M)) := by
  refine from_data step (fun n => ?_) hl hm hp d
  have hx : |(b n).p.x| ≤ 2*β/1000 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hz,he⟩ := h n
    rw [he]
    exact hz
  linarith only [q.short,(abs_le.mp hx).2]

end Critical.Shield.Alarm
