import Critical.AlarmFluxMixBuild
import Critical.AlarmScaleThreshold
import Critical.AlarmScaleWindow

/-! The unmarked fourth moment follows from the actual pointwise
thresholds at the physical heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

section
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


open Mass.Force

variable {N H b z₁ c w t : ℝ}

theorem fourth_estimate (hH : 0 ≤ H) (hb : 0 < b) (hz₁ : 0 < z₁) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {t w : ℝ} (ht : 0 < t), 0 < w →
      (∀ f, Measurable (fun z => V z f)) →
      (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) →
      (∀ z x y, |raw ht (V z) (x,y)| ≤ H*w⁻¹^6*edge b w x y) →
      RoughWindow μ V ht w n (tiny n^255/2) z₁ c 1 →
      Fourth μ (raw ht ∘ V) w (tiny n^255) := by
  have hk := mul_nonneg hH (loss_nonneg b)
  obtain ⟨C,hC,hh⟩ := Source.window hk hz₁ hc le_rfl
  have he := tiny_zero.pow 255
  rw [zero_pow (by decide : (255:ℕ) ≠ 0)] at he
  filter_upwards [eventually_gt_atTop (0:ℝ),tiny_margins (C*Real.sqrt (4:ℕ)),
    he.eventually (ge_mem_nhds hz₁)] with n hn hcap hs
  intro Z _ μ _ V t w ht hw hm hV hb' hr p q
  have hp := tiny_pos hn
  obtain ⟨hi,hb₀⟩ := hh ht hw hn (by positivity)
    (by linarith : tiny n^255/2 ≤ z₁) hm hr p 4 (by decide)
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) hi
    (.of_forall ?_)).trans (hb₀.trans (pow_le_pow_left₀ (by positivity) ?_ 4))
  · intro z
    apply pow_le_pow_left₀ (abs_nonneg _)
    change |w^6*(1+dist p q/w)^16*raw ht (V z) (p,q)| ≤ _
    rw [abs_mul,abs_of_pos (by positivity : 0 < w^6*(1+dist p q/w)^16)]
    have hu := (row_bound ht hw hb hH (V z) (hV z) (hb' z) p q).1
    rw [physicalNonlinearWeight,← div_eq_mul_inv,div_div] at hu
    exact (le_div_iff₀' (by positivity)).mp hu
  rw [div_eq_mul_inv (C*Real.sqrt (4:ℕ)),← tiny_sqrt hn,pow_succ _ 255]
  linarith only [mul_le_mul_of_nonneg_right hcap (pow_nonneg hp.le 255)]

end

section
open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}


open Mass.Force
variable {f z₁ c : ℝ}

theorem ordinary_input (hH : 0 ≤ H) (hb : 0 < b) (hf : 0 < f) (hz₁ : 0 < z₁)
    (hu : z₁ ≤ 1) (hc : 0 < c) {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hp : PointEstimates v f z₁ c) :
    ∀ᶠ n in atTop, ∀ j ≤ (v n).j, ∀ x ∈
      Icc ((full (v n)).logRadius j) ((full (v n)).logRadius (j+1)),
      Deck W φ (v n) j x H b ((full (v n)).field j x) →
      FourthSlot (supply P) ((full (v n)).field j x) x (tiny (length v n)^255) := by
  obtain ⟨K,N₀,hK,hs⟩ := Scan.point_window (L := L) (B := B) W φ m hf hc
  filter_upwards [hl.eventually_ge_atTop N₀,hp K hK,
    hl.eventually (Visit.Retained.log_admissible hf),
    hl.eventually (fourth_estimate hH hb hz₁ (half_pos hc))] with n hn h₀ ht h₁
  intro j hj x hx d
  have hh := hs (ho n) hn (full (v n)) j hj x hx hu (h₀ j hj x hx)
  refine h₁ (Force.eighth x) (Real.exp_pos _) ((full (v n)).measurable_field
    (ho n).regular hj hx) d.field.sym ?_ ?_
  · obtain ⟨F,hF,hg,he⟩ := d.localize
    intro z p q
    change |(raw (Force.eighth x) ∘ (full (v n)).field j x) z (p,q)| ≤ _
    rw [he]
    exact hg.edges _ p q
  intro p t ht'
  exact hh p t ⟨ht.trans ht'.1,ht'.2⟩

end
end Critical.Shield.Alarm.OffBall.Source.Mark

