import PaperAlignment.PowerSigmaTurn
import PaperAlignment.PowerSigmaCompact
import PaperAlignment.PowerSmallKernel

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance greenRatioEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000
open Alarm.OffBall Alarm.OffBall.Source Tangent.Even Board.Green
variable {Y : Type} [MeasurableSpace Y] {β A b C : ℝ} (a : Contact Y β) (p : UnitTorus × UnitTorus)

def entrySizeRatio (b : ℝ) (z : Y) : ℝ :=
  b^6 * ‖physicalHeatSmoothedKernel (ratioCold a) (a.field z) p‖

theorem entry_measRatio (b : ℝ) : Measurable (entrySizeRatio a p b) := by
  let v := physicalHeatVector (L:=1) (ratioCold a)
  have hc : Continuous (fun w : UnitTorusL2 => ⟪v p.1,w⟫_ℂ) := continuous_const.inner continuous_id
  exact measurable_const.mul (hc.measurable.comp (a.field_meas (v p.2))).norm

theorem entry_differenceRatio {z z' : Y} {D : ℝ} (hb : 0 < b)
    (he : ‖physicalHeatSmoothedKernel (ratioCold a) (a.field z-a.field z') p‖ ≤ D / b^6) :
    entrySizeRatio a p b z ≤ entrySizeRatio a p b z' + D := by
  have hh : ‖physicalHeatSmoothedKernel (ratioCold a) (a.field z) p -
      physicalHeatSmoothedKernel (ratioCold a) (a.field z') p‖ ≤ D / b^6 := by
    simpa only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right] using he
  rw [le_div_iff₀' (by positivity)] at hh
  unfold entrySizeRatio
  have hu := mul_le_mul_of_nonneg_left (norm_sub_norm_le
    (physicalHeatSmoothedKernel (ratioCold a) (a.field z) p)
    (physicalHeatSmoothedKernel (ratioCold a) (a.field z') p)) (pow_nonneg hb.le 6)
  linarith only [hu,hh]

theorem entry_priceRatio (D : ℕ) {μ : Measure Y} [IsFiniteMeasure μ] (hC : 0 ≤ C) :
    ∀ᶠ A in atTop, ∀ {b : ℝ}, 0 < b → ∀ (a : Contact Y β) (p : UnitTorus × UnitTorus),
      Bound μ (2*orderAt A) (fun z => physicalHeatSmoothedKernel (ratioCold a) (a.field z) p)
        (Arc.weight b p.1 p.2*(C*Arc.Scale.price A (2*orderAt A)/b^6)) →
      μ.real {z | A^(-1/8:ℝ)/2 < entrySizeRatio a p b z} ≤ Real.exp (-greenRate D A*A)/8 := by
  let L : ℝ := 128*((D+36:ℕ):ℝ)
  filter_upwards [Spatial.Quartic.log_cost (by norm_num : (0:ℝ) < 1/8) L 8,
    pressure_price (show 0 ≤ 2*C by positivity),eventually_ge_atTop (1:ℝ)]
    with A h hl ha b hb a p he
  have hp := zero_lt_one.trans_le ha
  have ho := orderAt_pos hp
  have hw : Arc.weight b p.1 p.2 ≤ 1 := by
    unfold Arc.weight physicalNonlinearWeight
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have ht := hl le_rfl (R:=1) zero_le_one (Real.one_le_rpow ha (by norm_num))
  have hc : C * Arc.Scale.price A (2*orderAt A) ≤ A^(-1/8:ℝ)/2 * Real.exp (-1) := by
    have hu := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha
      (by norm_num : (-1/3:ℝ) ≤ -1/8)) (Real.exp_pos (-1)).le
    linarith only [ht,hu]
  refine le_trans (tail (by positivity : 2*orderAt A ≠ 0) (by positivity : 0 < A^(-1/8:ℝ)/2)
    (F:=entrySizeRatio a p b) ?_) ?_
  · apply (he.norm.scale (b^6)).mono
    rw [Real.norm_of_nonneg (by positivity),mul_left_comm,mul_div_cancel₀ _ (by positivity)]
    exact (mul_le_of_le_one_left (mul_nonneg hC (Arc.Scale.pos ha _).le) hw).trans hc
  have ht' : greenRate D A*A = 1+L*Real.log A := div_mul_cancel₀ _ hp.ne'
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  refine (mul_le_mul_of_nonneg_left (show 8 ≤ Real.exp 7 by
    linarith only [Real.add_one_le_exp 7]) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp,neg_mul,ht']
  push_cast
  unfold orderAt
  linarith only [h,Nat.le_ceil (A^(1/8:ℝ)),show 0 ≤ A^(1/8:ℝ) by positivity]


end Critical.Shield.Method.Vary.Gauge.Room

end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance greenRatioLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem entry_localRatio {C D χ : ℝ} (N Q:ℝ) (hC:0 ≤ C) (hD:0 ≤ D) (hχ:0 < χ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : Trajectory.Body} (h : s.Room (-A,x,0))
      {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      t ≤ 0 → A^28*s.startTime ≤ (Real.exp t)^2 →
      h.RawCells j χ (max 0 Q + 3) →
      (∃ E : Set (ℕ → Ω), MeasurableSet E ∧
        (ν₀).real E ≤ Real.exp (-8*((max 0 Q + 3)*A)) ∧
        ∀ z ∉ E, ColumnTestRatio (h.contact hj.le ht) z s.startTime (Real.exp t) D) →
      (∀ p : UnitTorus × UnitTorus,
        Bound ν₀ (2*Green.orderAt A) (fun z =>
          physicalHeatSmoothedKernel (Green.ratioCold (h.contact hj.le ht)) ((h.contact hj.le ht).field z) p)
          (Arc.weight (Real.exp t) p.1 p.2*(C*Arc.Scale.price A (2*Green.orderAt A)/(Real.exp t)^6))) →
      ∀ (p : UnitTorus × UnitTorus) (y : UnitTorus) (U : Set UnitTorus),
        U ⊆ Metric.closedBall y (Real.exp t/A^20) →
        Cloud.SmallConclusion ν₀ (rawInfo W U).space
          {z | A^(-1/8:ℝ) < entrySizeRatio (h.contact hj.le ht) p (Real.exp t) z} A N Q := by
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
  let a := h.contact hj.le ht
  have hm : a.S = Real.exp t^2 := h.true_arc_time hj.le ht
  have hu₁ : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr hu
  let ρ := Real.exp t/A^20
  let V := Metric.closedBall y ρ
  have hρ : ρ ≤ Real.exp t/A^13 := div_le_div_of_nonneg_left hb.le
    (by have := s.pos; positivity) (pow_le_pow_right₀ ha₁ (by decide))
  obtain ⟨hb₀,hτ'⟩ := late_buffer s ((Nat.zero_le _).trans_lt hj) hbuf hb hτ
  have htest := h.compact_kernelRatio hj ht hw ha hL hπ hd hφ hb hu₁ hm
    (buffer_pair (by linarith only [ha]) hb hρ hb₀) hτ' hD y
  have hχ' : 2 ≤ χ*A := (div_le_iff₀' hχ).mp hn
  have hh : Real.exp t^2 ≤ 2*s.grid.t j := hm.ge.trans ((h.shot_after hj ht).trans
    ((s.grid.step j hj).2.trans (mul_le_mul_of_nonneg_right
      (by linarith only [q.setup.step,q.setup.small]) (s.grid.pos j).le)))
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
    exact (h.conditional_quiet hj.le hcell 24 y y hL'
      (fun l _ hl => turn_lens_price ha₁ hχ' (s.grid.pos _) hh hl (max_le hb₀ hρ))).trans
      (hq ((Nat.cast_le.mpr hj.le).trans s.grid.count) (by linarith) measureReal_nonneg)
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

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance greenRatioKernelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem T_small_kernel_ratio (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
        ∃ h : s.Room (-A,x,0),
        ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
          t < -β*A → A^28*s.startTime ≤ (Real.exp t)^2 →
          ∀ (p : UnitTorus × UnitTorus) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.exp t/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space
            {z | A^(-1/8:ℝ) < entrySizeRatio (h.contact hj ht) p (Real.exp t) z} A N Q := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  have hH : 1 ≤ max 0 Q + 3 := by have := le_max_left 0 Q; linarith
  let d : Spatial.Deep.Depth := ⟨max 0 Q + 3,hH⟩
  have hd := Spatial.Deep.depth_pos d
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hd.le,
    Alarm.OffBall.clipping W φ (show 0 ≤ 64*d.val by positivity),
    eventually_gt_atTop (0:ℝ)] with B hg hp hk hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (crop_rolling W φ m hb b hd.le hp hT hh hδ hu),
    ht.eventually (physical_columnsRatio W φ m hb b (ζ₀:=d) hk hT hh hδ hu),
    eventually_gt_atTop (0:ℝ)] with R hr hr₁ hR
  filter_upwards [hr,ht.eventually hr₁,ht.eventually
    (turn_ratio W φ m hb b hT hh hδ hu (show 0 < 2*R by positivity))] with J hj hj₁ hj₂
  obtain ⟨κ,hκ,ho⟩ := hj
  obtain ⟨D,hD,hcol⟩ := hj₁
  obtain ⟨C,hC,hc⟩ := hj₂
  filter_upwards [ho,hcol,hc,entry_localRatio (W:=W) (φ:=φ) (m:=m) (B:=B) N Q hC.le hD hκ,
    eventually_ge_atTop ((1024/β)^2),eventually_ge_atTop thermalSpan] with A hcrop ha h₁ h₂ hlarge hspan
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have hq := s.grid.first_spec he₀ hstop.ge
  have p' : s.Shot (-β*A) := ⟨hq.1,hq.2⟩
  have hP : (-A,x,0) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  specialize hcrop s (w:=(-A,x,0)) p'
  rw [show -(-A,x,(0:Trajectory.Body)).1 = A from neg_neg A] at hcrop
  have hc := hcrop s h hP rfl le_rfl (FlatBoard.terminal_duty hf)
  intro j t hj ht' ht₂ hτ
  have hj₁ : j ≤ s.grid.firstFace (-β*A) := by
    by_contra! h
    exact (not_le.mpr ht₂) ((p'.arc.2.trans (s.grid.logPoint_mono h)).trans ht'.1)
  have hj₂ : j < s.grid.k := lt_of_le_of_ne hj (fun he =>
    (not_le.mpr ht₂) (hstop.ge.trans (he ▸ ht'.1)))
  have hv : Through (s.rolling (-(-A,x,(0:Trajectory.Body)).1) x) P t (2*R) := by
    change Through (s.rolling (- -A) x) P _ _
    rw [neg_neg]
    apply (s.through s x le_rfl rfl ht₂).mpr
    exact fun j hj t h ht => hf j hj t h (ht.trans ht₂.le)
  obtain ⟨E,hE,he,hgood⟩ := ha h (show Gauge W φ m B (- -A) by rw [neg_neg]; exact s) hj ht'
    (by simp) (by simp) (by change _ < -β*(- -A); rwa [neg_neg])
    (by change Trajectory.Body.Safe β (2*J) (- -A) x; rwa [neg_neg]) hv
  have ht₀ := ht₂.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le)
  refine h₂ h hj₂ ht' ht₀ hτ (fun l hl => hc l (hl.trans_le hj₁)) ⟨E,hE,?_,hgood⟩ ?_
  · simpa only [neg_neg] using he
  have hs : s.grid.logPoint 0 ≤ t-Real.log thermalSpan/2 := by
    have hh : thermalSpan ≤ A^28 := hspan.trans (le_self_pow₀ (thermalSpan_ge.trans hspan) (by decide))
    have hu : s.startTime ≤ Real.exp (t-Real.log thermalSpan/2)^2 := by
      change s.startTime ≤ radiusTime (t-Real.log thermalSpan/2)
      rw [peel_ratio,le_div_iff₀' thermalSpan_pos]
      exact (mul_le_mul_of_nonneg_right hh s.startTime_pos.le).trans hτ
    rw [Mesh.logPoint,Nat.zero_min,s.grid.start]
    exact (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr s.startTime_pos)).mpr
      (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu⟩)
  exact h₁ h hx hf hj₂ ht' hs ht₂ _ (Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos s.pos))

end Critical.Shield.Method.Vary.Gauge.Room
end

