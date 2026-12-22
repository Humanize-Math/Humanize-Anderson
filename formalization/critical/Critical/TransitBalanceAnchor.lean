import Critical.TransitBalanceSources

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory PAM4D FixedMass Finset Modes Set Seed Method Readout Mass
open scoped FixedMass Topology
local instance transitBalanceAnchorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

open ProbabilityTheory

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

def SpeedAnchors (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) (ρ : ℝ) : Prop :=
  ∃ A : ℝ, ∃ e : ℕ → ℝ, Fades (length b) ρ e ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
      (step n).Anchored (e n)


variable {step : ∀ n, (b n).Retained} {ρ : ℝ}

theorem SpeedAnchors.plain (d : SpeedAnchors W φ L B step ρ) : Anchors W φ L B step := by
  obtain ⟨A,e,he,h⟩ := d
  exact ⟨A,e,he.plain,h⟩

theorem BareSources.priced (d : BareSources W φ L B step) (p : m.Profiles)
    (hmv : MovingProbes m) (hl : Tendsto (length b) atTop atTop)
    (r : Reference b) (hr : ρ < 1/8) : SpeedAnchors W φ L B step ρ := by
  obtain ⟨A,e,he,hc⟩ := d.rate p hmv hl hr
  obtain ⟨R,_,hs⟩ := Visit.Retained.seeds_window W φ m L B A hmv
  have hj := Visit.Retained.column_window W φ m L B hmv
  let H (n : ℕ) := max (e n) (max (R/fourthRoot (length b n)) (1/length b n))
  have hH : Fades (length b) ρ H := he.join ((Fades.fourth hl
    (by linarith only [hr] : ρ < 1/4) R).join (Fades.inv hl (by linarith only [hr]) 1) hl) hl
  have h₂ : Tendsto (fun n => coefficient (r.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp r.near).const_mul (2*Real.pi^2))
  refine ⟨A,_,(hH.scale 15368).scale 10,?_⟩
  filter_upwards [hc,hl.eventually hs,hl.eventually hj,hl.eventually (eventually_ge_atTop (1:ℝ)),
    hH.plain.eventually (ge_mem_nhds zero_lt_one),
    (hH.scale 15368).plain.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn h₃ h₄ hl' hu hv' ht
  obtain ⟨c,hb,hm⟩ := hn.1
  have hi := Visit.Retained.strength_bound hb.origin ht.le (r.clock n)
  have hd : (step n).SmoothMoments (H n) := hn.2.mono (le_max_left _ _)
  have hu' : 1/length b n ≤ H n := le_max_of_le_right (le_max_right _ _)
  have hv : R/fourthRoot (length b n) ≤ H n := le_max_of_le_right (le_max_left _ _)
  have hh := hd.localize hl' hu hu' hv
    (h₃ (step n) hb.origin hb rfl hi hm) (h₄ (step n) hb.origin rfl)
  exact ⟨hn.1,(hh.transported hb.origin).anchored hb.origin hl' hv'⟩


