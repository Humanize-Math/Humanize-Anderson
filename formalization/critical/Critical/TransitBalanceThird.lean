import Critical.TransitBalanceDynamics

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalanceThirdInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {ρ J : ℝ}


open Mass.Force
variable {H b K f z₁ c A : ℝ}

def PricedThird (step : ∀ n, (v n).Retained) (ρ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Fades (length v) ρ e ∧ ∀ᶠ n in atTop,
    let t := (full (v n)).logRadius
    ∀ l < (step n).k, ∀ x ∈ Ioo (t l) (t (l+1)),
      volumeCost (cubicAt (v n) l x) ≤
        radiusTime x * (e n/length v n + e n*Real.exp (-(x-t 0)))

theorem priced_four (hspeed : ρ < 1/512)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hH : 0 ≤ H) (hb : 0 < b) (hK : 0 < K)
    (h : ∀ᶠ n in atTop, ∀ j < (step n).k,
      ∀ x ∈ Ioo ((full (v n)).logRadius j) ((full (v n)).logRadius (j+1)),
        Four W φ (v n) j x H b K) : PricedThird step ρ := by
  obtain ⟨C,hC,hc⟩ := thin_cost W φ m L B hH hb hK
  have ht := (Fades.tiny hl hspeed).scale (2*C)
  refine ⟨_,ht,?_⟩
  filter_upwards [h,hl.eventually_ge_atTop 1] with n hn h₁
  dsimp only
  intro j hj x hx
  have hh := hn j hj x hx
  have hi := hj.le.trans (step n).prior
  have hx' := Ioo_subset_Icc_self hx
  have h₂ := hc (ho n) h₁ hi hx' (by decide : 514 ≤ 8+510) hh.mark hh.original
  have h₃ := hc (ho n) h₁ hi hx' (by decide : 514 ≤ 255+263) hh.ordinary hh.mixed
  have hg := (sym_fields (full (v n)) (ho n) hi hx').2
  rw [cubicAt,scaled_cubic _ _ hg,price_smul (Mass.pos _).le]
  have hu := tiny_pos (v n).p.i.length_pos
  refine mul_le_mul_of_nonneg_left ((volumeCost_add_le _ _).trans
    ((add_le_add h₂ h₃).trans (le_add_of_le_of_nonneg ?_ (by positivity)))) (Mass.pos x).le
  unfold length
  ring_nf
  exact le_rfl

theorem FirstMark.priced (h : FirstMark step) (hspeed : ρ < 1/512) (ht : m.Profiles) (hmv : MovingProbes m)
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) : PricedThird step ρ := by
  obtain ⟨H,b,D,γ,N,hH,hb,hD,hγ,hbase⟩ := bundle_bound W φ m ht hmv L B
  let R := 1 + H^3*loss (b/2)^4
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hr' : H^3*loss (b/2)^4 ≤ R^4 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ hr (by decide))
  obtain ⟨K,hK,hs⟩ := Base.build (W := W) (φ := φ) (m := m) hγ hD hH hb
    (zero_lt_one.trans_le hr)
  refine priced_four hspeed ho hl hH hb hK ?_
  filter_upwards [h,hl.eventually_ge_atTop N,ordinary_input hH hb hf hz₁ hu hc ho hl hp]
    with n hi hn hd
  intro j hj x hx
  have hj' := hj.le.trans (step n).prior
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨d,hL⟩ := hbase (ho n) hn hj' hx'
  refine hs hL d ?_ (mark_input hH hb hr' d.mark (hi j hj x hx))
  intro p l
  have hu₀ := tiny_pos (v n).p.i.length_pos
  exact (hd j hj' x hx' d.ordinary p l).trans (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_left (by positivity) hr) 4)

theorem priced_third (hspeed : ρ < 1/512) (h : m.Profiles) (hmv : MovingProbes m)
    (hf : 0 < f) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) (hb : 0 < B) (hA : 0 ≤ A)
    (hs : Boot.Size W φ L B A v) : PricedThird step ρ :=
  (first_mark (step := step) h hmv hf hz₁ hu hc ho hl hp hb hA hs).priced hspeed
    h hmv hf hz₁ hu hc ho hl hp

end Critical.Shield.Alarm.OffBall.Source.Mark
