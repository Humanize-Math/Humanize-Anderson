import Critical.AlarmFluxMixSeed
import Critical.AlarmFluxMixJumps

/-! Initial and insertion terms are paid on the same physical
prefix as the ordinary estimates. Only a same-time smooth-source
estimate is needed for the mixed marked response. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained}

def MixedSmooth (step : ∀ n, (v n).Retained) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    let t := (full (v n)).logRadius
    ∀ l < (step n).k, ∀ x ∈ Ioo (t l) (t (l+1)),
      volumeCost (mixedSource (v n) x l x) ≤
        radiusTime x * (e n/length v n + e n*Real.exp (-(x-t 0)))

theorem MixedSmooth.anchors (d : MixedSmooth step) (p : m.Profiles) (hmv : MovingProbes m)
    (hl : Tendsto (length v) atTop atTop) (r : Reference v)
    (a : Anchors W φ L B step) (ho : ∀ n, (v n).p.Origin W φ L B) :
    MixedAnchors step := by
  obtain ⟨A,u,hu,ha⟩ := a
  obtain ⟨e,he,hc⟩ := d
  obtain ⟨R,hR,hs⟩ := seed_uniform W φ m p hmv L B A
  have hj := jump_uniform W φ m p hmv L B
  let T := 5+4*(2/(10*q.setup.δ))^2
  have ht : 0 ≤ T := by unfold T; positivity
  let H (n : ℕ) := max (e n) (max (R/fourthRoot (length v n)) (T/length v n))
  have h₀ : Tendsto (fun n => R/fourthRoot (length v n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (fourthRoot_top.comp hl)
  have h₁ : Tendsto (fun n => T/length v n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self] using he.max (h₀.max h₁)
  have h₂ : Tendsto (fun n => coefficient (r.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have hh : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((hh.tendsto _).comp r.near).const_mul (2*Real.pi^2))
  refine MixedAnchors.of_local ho hH ?_
  filter_upwards [hc,ha,hl.eventually hs,hl.eventually hj,hl.eventually (eventually_ge_atTop (1:ℝ)),
    hu.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn hv h₃ h₄ hl' hg hf
  obtain ⟨c,hb,hm⟩ := hv.1
  have hp := (v n).p.i.length_pos
  have hi := Visit.Retained.strength_bound hb.origin hf.le (r.clock n)
  have hu' : T/length v n ≤ H n := le_max_of_le_right (le_max_right _ _)
  have hv' : R/fourthRoot (length v n) ≤ H n := le_max_of_le_right (le_max_left _ _)
  have he' : e n ≤ H n := le_max_left _ _
  refine ⟨(div_nonneg ht hp.le).trans hu',?_,?_,?_⟩
  · exact (h₃ (step n) hb.origin hb rfl hi hm hv.2 hg).trans
      (mul_le_mul_of_nonneg_left hv' (Mass.pos _).le)
  · refine (h₄ (step n) hb.origin rfl hv.2 hg).trans ?_
    change T / length v n ^ 3 ≤ H n / length v n
    rw [show T / length v n^3 = T / length v n / length v n / length v n by ring]
    exact div_le_div_of_nonneg_right ((div_le_self (div_nonneg ht hp.le) hl').trans hu') hp.le
  intro l hj x hx
  exact (hn l hj x hx).trans (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right he' hp.le)
      (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le)) (Mass.pos _).le)

end Critical.Shield.Alarm.OffBall.Source.Mark

