import Critical.AlarmScalePeel
import Critical.AlarmScalePowers

/-! The fixed logarithmic window fits below a power threshold with
room for a uniform bound on the first eight moments. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass OffBall.Source
open scoped FixedMass Topology InnerProductSpace
local instance scaleThresholdFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {f z₁ c : ℝ}

theorem log_admissible (hf : 0 < f) :
    ∀ᶠ N : ℝ in atTop, roughThreshold f N 4 ≤ Force.slotSize N/2 := by
  have he : Tendsto (fun N => 16*f*((Real.log N)^4/N^(1/512:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ)
        (by norm_num : (0:ℝ) < 1/512)).tendsto_div_nhds_zero.const_mul (16*f))
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)),he.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with N hn hl hh
  have hp := Force.tiny_pos hn
  have hr : N^(-1/2:ℝ) = Force.tiny N^256 := by
    rw [Force.tiny_pow hn]
    norm_num
  have hs : Force.tiny N = (N^(1/512:ℝ))⁻¹ := by
    rw [Force.tiny,neg_div,Real.rpow_neg hn.le]
  rw [roughThreshold,hr,pow_succ _ 255,Force.slotSize]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log N)
    (by linarith : 1+Real.log N ≤ 2*Real.log N) 4) (by positivity)).trans ?_
  rw [hs]
  rw [div_eq_mul_inv] at hh
  linarith only [mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ ((N^(1/512:ℝ))⁻¹)^255)]

def Windows (r : v.Retained) (z₁ c : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    RoughWindow (supply P) (r.field j x) (Force.peeling x) (Real.exp x)
      v.p.i.length (Force.slotSize v.p.i.length/2) z₁ c 1

theorem Peel.estimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hf : 0 < f) (hz₁ : z₁ ≤ 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = N → r.Peel f z₁ K c → r.Windows z₁ (c/2) := by
  obtain ⟨K,N₀,hK,hs⟩ := peel_window (L := L) (B := B) W φ m hf hc
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N₀,log_admissible hf] with N hn ht
  intro s v r ho hl h j hj x hx u z hz
  subst N
  exact hs ho hn r j hj x hx hz₁ (h j hj x hx) u z ⟨ht.trans hz.1,hz.2⟩

end Critical.Shield.Alarm.Visit.Retained
