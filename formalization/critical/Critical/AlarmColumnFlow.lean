import Critical.AlarmColumnSeeds
import Critical.AlarmPDEData

/-! Initial and insertion costs are automatic under the physical
parameters. Only estimates on individual smooth intervals enter the
anchored marginal argument below. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance colFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained
variable (r : v.Retained)


local notation "N" => v.p.i.length
local notation "x₀" => r.logRadius 0


structure SmoothMoments (H : ℝ) : Prop where
  positive : 0 ≤ H
  crude : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |r.level j x| ≤ H/Real.sqrt N ∧ |r.profile j x| ≤ H/Real.sqrt N
  smooth₂ : ∀ j ≤ r.k, ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    LocalizedCost x (H/N) (r.pairInsertion j x x)
  smooth₃ : ∀ j ≤ r.k, ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    volumeCost (r.cubicInsertion j x x) ≤
      radiusTime x * (H/N/N + H/N * Real.exp (-(x-x₀)))


namespace SmoothMoments
variable {r : v.Retained} {H H' : ℝ}

theorem mono (d : r.SmoothMoments H) (h : H ≤ H') : r.SmoothMoments H' := by
  have hn := v.p.i.length_pos
  refine ⟨d.positive.trans h,?_,?_,?_⟩
  · intro j hj x hx
    have hu := div_le_div_of_nonneg_right h (Real.sqrt_nonneg N)
    exact ⟨(d.crude j hj x hx).1.trans hu,(d.crude j hj x hx).2.trans hu⟩
  · intro j hj x hx
    exact (d.smooth₂ j hj x hx).mono (div_le_div_of_nonneg_right h hn.le)
  · intro j hj x hx
    refine (d.smooth₃ j hj x hx).trans (mul_le_mul_of_nonneg_left ?_ (Mass.pos _).le)
    have hu := div_le_div_of_nonneg_right h hn.le
    exact add_le_add (div_le_div_of_nonneg_right hu hn.le)
      (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)

theorem localize (d : r.SmoothMoments H) (hn : 1 ≤ N) (hu : H ≤ 1) (hl : 1/N ≤ H)
    {R : ℝ} (hr : R/fourthRoot N ≤ H)
    (hs : LocalizedCost (r.logRadius 0) (R/fourthRoot N/Real.sqrt N) (r.pairKernel (r.logRadius 0) 0 (r.logRadius 0)) ∧
      volumeCost (r.cubicKernel (r.logRadius 0) 0 (r.logRadius 0)) ≤ radiusTime (r.logRadius 0) * (R/fourthRoot N/N))
    (hj : (∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), |r.profile j x| ≤ 1) →
      (∑ l ∈ Finset.range r.k, r.pairCorrection l) ≤ 1/N^3 ∧
      (∑ l ∈ Finset.range r.k, r.cubicCorrection l) ≤ 1/N^3) :
    r.LocalMoments H := by
  have hp := v.p.i.length_pos
  have ht : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hn
  obtain ⟨h₂,h₃⟩ := hj (fun j hj x hx => (d.crude j hj x hx).2.trans
    ((div_le_self d.positive ht).trans hu))
  have he : 1/N^3 ≤ H/N/N := (show 1/N^3 = 1/N/N/N by ring).le.trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hl hp.le) hp.le)
  exact ⟨d.positive,d.crude,hs.1.mono (div_le_div_of_nonneg_right hr (Real.sqrt_nonneg _)),
    hs.2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hp.le)
      (Mass.pos _).le),h₂.trans (he.trans (div_le_self (div_nonneg d.positive hp.le) hn)),
    h₃.trans he,d.smooth₂,d.smooth₃⟩

end SmoothMoments
end Visit.Retained

structure Columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ (A : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).SmoothMoments (e n)

theorem Columns.anchors {step : ∀ n, (b n).Retained}
    (d : Columns W φ L B step) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : Anchors W φ L B step := by
  obtain ⟨A,e,he,hc⟩ := d.smooth
  obtain ⟨R,_,hs⟩ := Visit.Retained.seeds_window W φ m L B A hmv
  have hj := Visit.Retained.column_window W φ m L B hmv
  let H (n : ℕ) := max (e n) (max (R/fourthRoot (length b n)) (1/length b n))
  have h₀ : Tendsto (fun n => R/fourthRoot (length b n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (fourthRoot_top.comp hl)
  have h₁ : Tendsto (fun n => 1/length b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self] using he.max (h₀.max h₁)
  have h₂ : Tendsto (fun n => coefficient (r.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp r.near).const_mul (2*Real.pi^2))
  refine Anchors.of_local hl A hH ?_
  filter_upwards [hc,hl.eventually hs,hl.eventually hj,hl.eventually (eventually_ge_atTop (1:ℝ)),
    hH.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn h₃ h₄ hl' hu ht
  obtain ⟨c,hb,hm⟩ := hn.1
  have hi := Visit.Retained.strength_bound hb.origin ht.le (r.clock n)
  have hd : (step n).SmoothMoments (H n) := hn.2.mono (le_max_left _ _)
  have hu' : 1/length b n ≤ H n := le_max_of_le_right (le_max_right _ _)
  have hv : R/fourthRoot (length b n) ≤ H n := le_max_of_le_right (le_max_left _ _)
  exact ⟨hn.1,hd.localize hl' hu hu' hv
    (h₃ (step n) hb.origin hb rfl hi hm) (h₄ (step n) hb.origin rfl)⟩

end Critical.Shield.Alarm
