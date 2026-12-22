import Critical.AlarmEndWindow

/-! The endpoint-norm reduction on the actual random field. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance endPathsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem stationary (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
    {j : ℕ} (hj : j ≤ r.k) {x : ℝ} (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Force.Stationary (law P : Measure (Space Ω)) (r.field j x) x := by
  obtain ⟨_,hb⟩ := h.born
  obtain ⟨hl,hu⟩ := r.smooth_times hj hx
  obtain ⟨T,hm,he,ht⟩ := hb.smooth_tape hmv ((hj.trans r.prior).trans_lt v.inside)
    hl hu (r.experiment h hj hx)
  exact Force.tape_stationary W φ v.p.i m v.p.r j T hm he ht x

def EndpointCosts (κ : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.Costs (law P : Measure (Space Ω)) (r.field j x) x (r.profile j x)
      N κ (x - x₀)

theorem EndpointCosts.eventual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℝ in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained),
      v.p.Origin W φ L B → n = v.p.i.length → r.EndpointCosts κ → r.KernelHierarchy κ := by
  obtain ⟨J,hJ⟩ := spatial_cost hκ
  obtain ⟨A,hA⟩ := Force.heat_bound κ
  have ht := Force.allowance_zero.const_mul (A^4*J)
  rw [mul_zero] at ht
  have hw := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    hw.eventually (eventually_ge_atTop (2*Real.pi))] with n hn hπ
  intro scope v r h he d j hj x hx
  subst n
  exact (d j hj x hx).hierarchy (r.inputs h hj hx) (r.stationary h hmv hj hx)
    (hA (r.small_radii h hπ hj hx).1) hJ hn

end Visit.Retained

structure EndpointSources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ A κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).EndpointCosts κ

theorem EndpointSources.anchors {step : ∀ n, (b n).Retained}
    (d : EndpointSources W φ L B step) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : Anchors W φ L B step := by
  obtain ⟨A,κ,hκ,hs⟩ := d.smooth
  refine AritySources.anchors ?_ hmv hl r
  refine ⟨A,κ,hκ,?_⟩
  filter_upwards [hs,hl.eventually (Visit.Retained.EndpointCosts.eventual W φ m L B hmv hκ)]
    with n hn h₁
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,h₁ _ hc.origin rfl hn.2⟩

end Critical.Shield.Alarm
