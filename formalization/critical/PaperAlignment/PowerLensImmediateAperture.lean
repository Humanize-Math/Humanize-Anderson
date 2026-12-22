import PaperAlignment.PowerSigmaSmall
import PaperAlignment.PowerMicroEndCompact
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance greenRatioMovingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Tangent.Even Tangent.Even.Pieces Alarm.OffBall.Source
open Critical.Collar.Profile (layouts)
open private turn_lens_price from Critical.SpatialRestartOrbitTerminalPressure
variable {W φ} {β B A N Q J R : ℝ} {q : Plan β} {m : Method q.setup}

theorem entry_localRatio_moving {C D χ : ℝ} (N Q:ℝ) (hC:0 ≤ C) (hD:0 ≤ D) (hχ:0 < χ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : Trajectory.Body} (h : s.Room (-A,x,0))
      {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      t ≤ 0 → A^28*s.startTime ≤ (Real.exp t)^2 →
      h.RawCells j χ (max 0 Q + 3) →
      (∃ E : Set (ℕ → Ω), MeasurableSet E ∧
        (ν₀).real E ≤ Real.exp (-8*((max 0 Q + 3)*A)) ∧
        ∀ z ∉ E, ColumnTestRatio (h.contact hj ht) z s.startTime (Real.exp t) D) →
      (∀ p : UnitTorus × UnitTorus,
        Bound ν₀ (2*Green.orderAt A) (fun z =>
          physicalHeatSmoothedKernel (Green.ratioCold (h.contact hj ht)) ((h.contact hj ht).field z) p)
          (Arc.weight (Real.exp t) p.1 p.2*(C*Arc.Scale.price A (2*Green.orderAt A)/(Real.exp t)^6))) →
      ∀ (p : UnitTorus × UnitTorus) (y : UnitTorus) (U : Set UnitTorus),
        U ⊆ Metric.closedBall y (Real.exp t/A^19) →
        Cloud.SmallConclusion ν₀ (rawInfo W U).space
          {z | A^(-1/8:ℝ) < entrySizeRatio (h.contact hj ht) p (Real.exp t) z} A N Q := by
  filter_upwards [Cloud.polynomial_product N Q,entry_priceRatio (β:=β) (μ:=ν₀) ⌈N⌉₊ hC,entry_fee D,
    green_refresh_price q hχ ⌈N⌉₊ 24, eventually_ge_atTop (bufferPrice m φ B),
    eventually_ge_atTop (2/χ), eventually_ge_atTop (16:ℝ),eventually_ge_atTop layouts.choose,
    eventually_ge_atTop (8*m.dependency),eventually_ge_atTop (8*m.d.φ.radius)]
    with A hp ht' he hq hbuf hn ha hL hd hφ
  intro s x h j t hj ht hu hτ hcell hcol ht₁ p y U hU
  have ha₁ : 1 ≤ A := by linarith only [ha]
  have hw : A ≤ -(-A,x,(0:Trajectory.Body)).1 := by simp
  have hπ : 2*Real.pi < A := by linarith only [ha,Real.pi_le_four]
  have hb := Real.exp_pos t
  let a := h.contact hj ht
  have hm : a.S = Real.exp t^2 := h.true_arc_time hj ht
  have hu₁ : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr hu
  let ρ := Real.exp t/A^19
  let V := Metric.closedBall y ρ
  have hρ : ρ ≤ Real.exp t/A^13 := div_le_div_of_nonneg_left hb.le
    (by have := s.pos; positivity) (pow_le_pow_right₀ ha₁ (by decide))
  have hh := (arc_window (s:=s) hj ht).2
  have hk : 0 < j := Nat.pos_of_ne_zero fun he => by
    have hh' := hτ.trans hh
    rw [he,s.grid.start] at hh'
    have h₈ := le_self_pow₀ ha₁ (by decide : (28:ℕ) ≠ 0)
    exact (not_le_of_gt (mul_lt_mul_of_pos_right (show (2:ℝ) < A^28 by linarith only [ha,h₈])
      s.startTime_pos)) hh'
  obtain ⟨hb₀,hτ'⟩ := late_buffer s (hk.trans_le hj) hbuf hb hτ
  have htest := h.compact_kernelRatio_all hj ht hw ha hL hπ hd hφ hb hu₁ hm
    (buffer_pair (by linarith only [ha]) hb hρ hb₀) hτ' hD y
  have hχ' : 2 ≤ χ*A := (div_le_iff₀' hχ).mp hn
  let E := {z | A^(-1/8:ℝ) < entrySizeRatio a p (Real.exp t) z}
  let T := {z | A^(-1/8:ℝ)/2 < entrySizeRatio a p (Real.exp t) z}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (entry_measRatio _ _ _)
  have hT : MeasurableSet T := measurableSet_lt measurable_const (entry_measRatio _ _ _)
  obtain ⟨F,hF,hg,hgood⟩ := hcol
  let exc := Prod.fst ⁻¹' F ∪ Prod.snd ⁻¹' F
  have hex : (insideRefresh W y ρ).real exc ≤ Real.exp (-(max 0 Q+2)*A)/8 := by
    refine (Twin.both_exceptions (μ:=ν₀) (rawInfo W Vᶜ).le hF).trans
      ((add_le_add hg hg).trans ?_)
    have hx : 0 ≤ max 0 Q := le_max_left _ _
    have h' := Twin.doubled_tail ha (show 0 ≤ max 0 Q + 3 by linarith only [hx])
      (c:=(max 0 Q + 2)/256 - 2) (by linarith only [hx]) le_rfl
    rwa [show (256:ℝ)*((max 0 Q + 2)/256 - 2+2) = max 0 Q + 2 by ring] at h'
  refine hp (rawInfo W U).le hE ?_
  intro S hS
  have hS' : MeasurableSet[(rawInfo W V).space] S := rawInfo_mono hU S hS
  have hi : Indep (rawInfo W V).space (rawInfo W Vᶜ).space (ν₀) :=
    rawRead_indep W disjoint_compl_right
  have hquiet : ∀ L, MeasurableSet[(rawInfo W V).space] L →
      (ν₀).real ({z | ¬ h.Quiet j 24 y z} ∩ L) ≤
        Real.exp (-greenRate ⌈N⌉₊ A*A)/16 * (ν₀).real L + Real.exp (-(max 0 Q + 2)*A)/16 := by
    intro L hL'
    exact (h.conditional_quiet hj hcell 24 y y hL'
      (fun l _ hl => turn_lens_price ha₁ hχ' (s.grid.pos _) hh hl (max_le hb₀ hρ))).trans
      (hq ((Nat.cast_le.mpr hj).trans s.grid.count) (by linarith) measureReal_nonneg)
  have hs : (ν₀).real (E ∩ S) ≤ Real.exp (-greenRate ⌈N⌉₊ A*A)/4 * (ν₀).real S +
      Real.exp (-(max 0 Q + 2)*A)/4 := by
    refine Twin.refreshed_small (rawInfo W Vᶜ).le (rawInfo W V).le hi hS' hT hE (F:=exc)
      (Real.exp_pos _).le (ht' hb a p (ht₁ p)) hex hquiet ?_
    filter_upwards [htest] with z hz hf h₁ h₂ h₃
    have hu := entry_differenceRatio a p hb (hz (not_not.mp h₁) (not_not.mp h₂)
      (hgood _ (fun h => hf (.inl h))) (hgood _ (fun h => hf (.inr h))) p)
    change A^(-1/8:ℝ) < entrySizeRatio a p (Real.exp t) z.1 at h₃
    change A^(-1/8:ℝ)/2 < entrySizeRatio a p (Real.exp t) z.2
    linarith only [hu,he,h₃]
  exact hs.trans (add_le_add le_rfl (by linarith only [Real.exp_pos (-(max 0 Q + 2)*A)]))

end Critical.Shield.Method.Vary.Gauge.Room
end




