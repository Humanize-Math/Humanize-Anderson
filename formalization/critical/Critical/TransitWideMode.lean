import Critical.AlarmWideMean

/-! When trial lists vary with the heat radius, the proof uses the
localization and translation estimates separately. No common labelling
of the finite lists at different radii is required. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance transitWideModeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
private theorem initial_seed {n : ℕ} (hn : 3 ≤ n) (hb : 0 < B)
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

theorem retained_columns (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, (v n).Trusted)
    (step : ∀ n, (v n).Retained) : Anchors W φ (L+1) B step := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hh⟩ := Visit.Retained.Peel.hierarchy W φ m (L+1) B pr mv
    e.strength hz (min_le_right _ _) e.rate zero_le_one
  have he (n) := h.record _ (v n).allowed
  obtain ⟨r⟩ := WideRecord.reference hl he
  refine BareSources.anchors ?_ pr mv hl r
  refine ⟨|J| *(2*Real.pi)^2,?_⟩
  filter_upwards [WideRecord.size hl he,hl.eventually hh,h.survey hl ha K hK,
    h.lower hl ha,initial_seed (le_refl 3) hb hl he,initial_seed (show 3 ≤ 4 by decide) hb hl he]
      with n hc hh hp hh' h₃ h₄
  obtain ⟨c,hc,_,hu⟩ := hc
  refine ⟨⟨c,hc,hu⟩,hh (step n) hc.origin rfl ?_ (h₃ _) (h₄ _) (hh' _)⟩
  intro j hj x hx z hz
  have hy := hj.trans (step n).prior
  have hh := (hp j hy x (scan_arc hy (retained_arc (step n) hj hx))).2
  rw [PeelPoints,retained_field hc.origin (step n) hj hx] at hh
  exact hh z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

theorem mode_profile (h : SurveyRange W φ m L B J scope rates e)
    (hb : 0 < B) (pr : m.Profiles) (mv : MovingProbes m) (hK : 1 < (β/6)^(1/4:ℝ)*K)
    (hv : Tendsto (length v) atTop atTop) (ha : ∀ n, (v n).Trusted) :
    ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K := by
  obtain ⟨p,hp,ht⟩ := h.points
  have hh (ρ : ℕ → ℕ) (hr : StrictMono ρ) (b : ∀ n, Scan.Base (v (ρ n)))
      (hs : Tendsto (fun n => Mark.previousCost (v (ρ n)) (b n).p) atTop (𝓝 0)) :
      ∃ᶠ n in atTop, Mark.zeroMode (v n) 0 ≤ K := by
    let u := v ∘ ρ
    have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
    have h₀ (n) : (u n).Trusted := ha (ρ n)
    have ho (n) := h.origin _ (u n).allowed
    have hd := Mark.reduce_cost pr ho hu p.top hp p.rate p.strength (ht u hu h₀) b hs
    have he := Mark.endpoint_bound ho pr mv hu (by positivity) hb
      (WideRecord.size hu (fun n => h.record _ (u n).allowed)) hK hd
    exact hr.tendsto_atTop.frequently he.frequently
  by_cases hm : ∃ᶠ n in atTop, (v n).site.microscopic
  · obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop hm
    apply hh ρ hr (fun n => Scan.Base.micro (hi n))
    simp only [Scan.Base.micro,Mark.previousCost,Finset.range_zero,Finset.sum_empty]
    exact tendsto_const_nhds
  obtain ⟨ρ,hr,hi⟩ := extraction_of_frequently_atTop (not_frequently.mp hm).frequently
  let u := v ∘ ρ
  have hu : Tendsto (length u) atTop atTop := hv.comp hr.tendsto_atTop
  have h₀ (n) : (u n).Trusted := ha (ρ n)
  have ho (n) := h.origin _ (u n).allowed
  let step n := Classical.choice (Visit.after_start (v := u n) (ho n).regular (hi n))
  have hm := fun n => h.record _ (u n).allowed
  obtain ⟨r⟩ := WideRecord.reference hu hm
  have hc := h.retained_columns hb pr mv hu h₀ step
  have hd := Mark.mixed_third (step := step) pr mv p.strength p.top hp p.rate ho hu
    (ht u hu h₀) hb (by positivity) (WideRecord.size hu hm)
  have he := hd.smooth hc r ho hu pr p.top hp p.rate p.strength (ht u hu h₀)
  exact hh ρ hr (fun n => Scan.Base.grain (step n))
    (Mark.prefix_limit hc r ho hu (he.anchors pr mv hu r hc ho))

private theorem adjust_shift {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → UnitTorusOperator} {t s w N z₀ z₁ K c : ℝ} {hs : 0 < s} {ht : 0 < t}
    (h : s = t) (hp : SmallPoints μ V hs w N z₀ z₁ K c) :
    SmallPoints μ V ht w N z₀ z₁ K c := by subst t; exact hp

theorem uniform_points (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (e : TailRange) :
    ∃ e' : TailRange, e'.z ≤ 1 ∧
      ∀ {J : ℝ} {scope : Course (Space Ω) m → Prop} {rates : Contact.Rates},
      SurveyRange W φ m L B J scope rates e → ∀ (v : ℕ → Visit (law P : Measure (Space Ω)) scope),
      Tendsto (length v) atTop atTop → (∀ n, (v n).Trusted) →
      Scan.PointEstimates v e'.f e'.z e'.c := by
  obtain ⟨A,b,hA,hb,h₀⟩ := Scan.kernel_cost q (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨D,d,hD,hd,h₁⟩ := Scan.kernel_cost q (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE e.strength e.rate
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨F,c,hF,hc,hc'⟩ := double_window hA hb e.strength hz (half_pos e.rate)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨⟨F,min e.z 1,c,hF,hz,hc⟩,min_le_right _ _,?_⟩
  intro J scope rates h v hl ha K' _
  filter_upwards [h.survey hl ha K hK,hl.eventually hg,hl.eventually_ge_atTop (2*N₀),
    hl.eventually_ge_atTop 1] with n hh hn hlen hN
  intro j hj x hx
  let r := full (v n)
  have ho := h.origin _ (v n).allowed
  have hN' : N₀ ≤ (v n).p.N := by
    change 2*N₀ ≤ (v n).p.i.length at hlen
    linarith only [hlen,ho.high]
  have h₂ := (r.interval hx).2
  have hj' := hj.trans_lt (v n).inside
  have hw := Real.exp_pos x
  have hu : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans ((v n).p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans
      ((hN₀ _ hN' (v n).p.i ho.start.low).patch (v n).p.r _ hj')
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ hw.le hu (n := 2)]
  have he := h₀ r ho hj hx hu hπ (Force.peeling x) (by unfold radiusTime; ring) ht
  have he' := h₁ r ho hj hx hu hπ (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
    (by linarith only [ht])
  have hp := (hh j hj x (scan_arc hj hx)).2
  rw [PeelPoints,track_field r ho hj hx] at hp
  have hr := hn hw hu (Force.peeling x) (min_le_right e.z 1) he
    (fun z => hs x hu hd _ (he' z)) (μ := supply P)
    (fun z hz' => hp z ⟨hz'.1,hz'.2.trans (min_le_left _ _)⟩)
  have ht' : radiusTime x/16 ≤ (Real.exp x)^2 := by
    unfold radiusTime
    linarith only [sq_nonneg (Real.exp x)]
  exact adjust_shift (by change radiusTime x/16+radiusTime x/16 = radiusTime x/8; ring)
    (hc' hw (Force.peeling x) ht' hN (r.measurable_field ho.regular hj hx) he hr K')

end SurveyRange
end Critical.Shield.Method



