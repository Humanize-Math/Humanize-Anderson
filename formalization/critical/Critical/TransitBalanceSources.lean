import Critical.TransitBalanceProjection

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance transitBalanceSourcesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan

namespace SurveyRange

open OffBall.Source.Boot
private theorem prefix_seed {n : ℕ} (hn : 3 ≤ n) (hb : 0 < B)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ k, WideRecord W φ m L B J (v k).p) :
    ∀ᶠ k in atTop, ∀ r : (v k).Retained, r.SeedHeight n 1 := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨C,hC,h⟩ := start_bound φ m J hα hb hn
  filter_upwards [hl.eventually (seed_power C hC n),
    hl.eventually (Record.coupling_rates zero_lt_one),
    hl.eventually_ge_atTop (2*(φ.radius+3)),hl.eventually_ge_atTop (2*Real.pi)]
    with k hk hg h₁ h₂
  intro r z
  let i := (v k).p.i
  obtain ⟨c,hc,hm⟩ := (ha k).born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    change 2*(φ.radius+3) ≤ i.length at h₁
    linarith only [he,h₁]
  have hw := (start_small hc).1
  have hπ : 2*Real.pi*Real.exp (start (v k)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.pi)).trans ?_
    change 2*Real.pi ≤ i.length at h₂
    exact (le_div_iff₀ i.positive).mp (by linarith only [he,h₂])
  have ht : 2*(1/16*(Real.exp (start (v k)))^2) ≤ 1 := by
    linarith only [pow_le_one₀ (Real.exp_pos _).le (hw.trans i.small.le) (n := 2)]
  have hr : r.logRadius 0 = start (v k) := by
    rw [Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
    rfl
  rw [seed_identity hc.origin,one_mul,hr]
  exact (h W (v k) hc hclear hπ ht (hg _ (ha k).corridor).2.1 hm
    (fun j => (z (j,false),z (j,true)))).trans
      (div_le_div_of_nonneg_right (hk (ha k).corridor) (by positivity))

theorem retained_bare (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, (v n).Trusted)
    (step : ∀ n, (v n).Retained) : BareSources W φ (L+1) B step := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hh⟩ := Visit.Retained.Peel.hierarchy W φ m (L+1) B pr mv
    e.strength hz (min_le_right _ _) e.rate zero_le_one
  have he (n) := h.record _ (v n).allowed
  refine ⟨|J| *(2*Real.pi)^2,?_⟩
  filter_upwards [WideRecord.size hl he,hl.eventually hh,h.survey hl ha K hK,
    h.lower hl ha,prefix_seed (le_refl 3) hb hl he,prefix_seed (show 3 ≤ 4 by decide) hb hl he]
      with n hc hh hp hh' h₃ h₄
  obtain ⟨c,hc,_,hu⟩ := hc
  refine ⟨⟨c,hc,hu⟩,hh (step n) hc.origin rfl ?_ (h₃ _) (h₄ _) (hh' _)⟩
  intro j hj x hx z hz
  have hy := hj.trans (step n).prior
  have hh := (hp j hy x (scan_arc hy (retained_arc (step n) hj hx))).2
  rw [PeelPoints,retained_field hc.origin (step n) hj hx] at hh
  exact hh z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

end SurveyRange
end Critical.Shield.Method

namespace Critical.Shield.Alarm
open Filter MeasureTheory PAM4D FixedMass Finset Modes Set Seed Method Readout Mass
open scoped FixedMass Topology
local instance transitBalanceArrayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

open ProbabilityTheory

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {b : ℕ → Visit (law P : Measure (Space Ω)) scope}


variable {step : ∀ n, (b n).Retained} {ρ : ℝ}

theorem BareSources.rate (d : BareSources W φ L B step) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : Tendsto (length b) atTop atTop) (hr : ρ < 1/8) :
    ∃ (A : ℝ) (e : ℕ → ℝ), Fades (length b) ρ e ∧ ∀ᶠ n in atTop,
      (∃ c, (b n).p.Born W φ L B c ∧ |c-1| * (b n).p.i.ε^2 * Real.sqrt (length b n) ≤ A) ∧
        (step n).SmoothMoments (e n) := by
  obtain ⟨A,hs⟩ := d.smooth
  obtain ⟨κ,hκ,he⟩ := Visit.Retained.Bare.eventual W φ m L B hmv hm
  obtain ⟨J,γ,hd,hγ,hk⟩ := OffBall.Gaussian.kernel_bound
  let δ := min κ (γ/3)
  have hδ : 0 < δ := lt_min hκ (by positivity)
  have hg : 3*δ ≤ γ := by linarith only [show δ ≤ γ/3 from min_le_right _ _]
  obtain ⟨C,hC⟩ := spatial_cost hδ
  obtain ⟨Y,hY,hy⟩ := localized_diagonal
  have ht := ((Fades.eighth hl hr).scale 10).scale (1+3*J*C^2)
  have hw := Real.tendsto_exp_atTop.comp (hl.const_mul_atTop (half_pos q.setup.beta))
  refine ⟨A,_,ht.scale (1+(14+Y)*C),?_⟩
  filter_upwards [hs,hl.eventually he,hl.eventually
    (Visit.Retained.EndpointCosts.eventual W φ m L B hmv hκ),
    hl.eventually_ge_atTop 1,hw.eventually (eventually_ge_atTop (2*Real.pi)),
    ht.plain.eventually (ge_mem_nhds zero_lt_one)] with n hn h₁ h₂ h₃ hπ hu
  obtain ⟨c,hc,_⟩ := hn.1
  have hp := h₂ (step n) hc.origin rfl (h₁ (step n) hc.origin rfl hn.2)
  have h₀ := (hp.points hc.origin hmv h₃ hκ).source hc.origin hmv hπ hC
    (min_le_left _ _) hg hd hk
  exact ⟨hn.1,h₀.moments hC hY hy hc.origin h₃ hu⟩

end Critical.Shield.Alarm

