import Critical.AlarmEndPaths
import Critical.AlarmEndTape
import Critical.AlarmEndCoarse

/-! No spatial moments or exponential weights in the remaining
hypotheses. The padding, independence and attenuation are uniform
over all stages of every physical protocol in the sequence. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance endBottomFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace Visit.Retained

def Bare (r : v.Retained) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.BareCosts (law P : Measure (Space Ω)) (r.field j x) x (r.profile j x)
      v.p.i.length (x - r.logRadius 0)

theorem Bare.eventual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (hmv : MovingProbes m)
    (hm : m.Profiles) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℝ in atTop, ∀ {scope : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) scope} (r : v.Retained),
      v.p.Origin W φ L B → n = v.p.i.length → r.Bare → r.EndpointCosts κ := by
  obtain ⟨A,H,γ,N₀,hH,hγ,hs⟩ := Force.spreads W φ m L B hm
  let M := Force.tally A H γ
  have hk := Force.pace_pos hγ
  obtain ⟨J,hJ⟩ := spatial_cost (div_pos hk (by norm_num : (0:ℝ)<16))
  obtain ⟨U,hU⟩ := spatial_cost hk
  obtain ⟨D,hD⟩ := Force.heat_bound (Force.pace γ)
  refine ⟨(Force.pace γ/1024)/97,by positivity,?_⟩
  filter_upwards [Force.margins (Force.coarse M D U J),eventually_ge_atTop N₀,
    eventually_ge_atTop 1] with n he hn hn'
  intro scope v r h heq d j hj x hx
  subst n
  have h₀ := OffBall.Source.interval m r hj hx
  have hw := h₀.2.trans (v.p.r.unit _ ((hj.trans r.prior).trans_lt v.inside))
  have hu : Real.exp x ≤ 1 := by nlinarith
  have hi := r.inputs h hj hx
  have hr := (d j hj x hx).rough hi hn' (r.stationary h hmv hj hx)
    (hD hu) hU hJ (Force.tally_nonneg hH A γ) (hs h hn r j hj x hx)
  exact (d j hj x hx).costs hi hr hn' he

end Visit.Retained

structure BareSources (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B : ℝ) (step : ∀ n, (b n).Retained) : Prop where
  smooth : ∃ A : ℝ, ∀ᶠ n in atTop,
    (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
    (step n).Bare

theorem BareSources.anchors {step : ∀ n, (b n).Retained}
    (d : BareSources W φ L B step) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (r : Reference b) : Anchors W φ L B step := by
  obtain ⟨A,hs⟩ := d.smooth
  obtain ⟨κ,hκ,he⟩ := Visit.Retained.Bare.eventual W φ m L B hmv hm
  refine EndpointSources.anchors ?_ hmv hl r
  refine ⟨A,κ,hκ,?_⟩
  filter_upwards [hs,hl.eventually he] with n hn h₁
  obtain ⟨c,hc,_⟩ := hn.1
  exact ⟨hn.1,h₁ _ hc.origin rfl hn.2⟩

end Critical.Shield.Alarm
