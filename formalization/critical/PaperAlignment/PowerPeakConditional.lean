import PaperAlignment.PowerPeakDoubleMeas
import PaperAlignment.PowerPeakUniversal

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial Spatial.PulsePeak Shot

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable [HeatRatio] {β A B : ℝ} {q : Plan β} {m : Method q.setup} {s : Gauge W φ m B A}
variable {x : Trajectory.Body}

/-- Raw-input small-set and conditional exponential bounds. -/
def RawConditional (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ N Q A r : ℝ) (E : Set (ℕ → Ω)) :=
  ∀ (y : UnitTorus) (U : Set UnitTorus), U ⊆ Metric.closedBall y (χ*r) →
    (ν₀).real {z | Real.exp (-Cloud.exponent χ*A) <
      ((Seed.product P : Measure (ℕ → Ω))[E.indicator (fun _ => (1:ℝ))|(rawInfo W U).space]) z}
        ≤ Real.exp (-Q*A) ∧
    Cloud.SmallConclusion ν₀ (rawInfo W U).space E A N Q

def ConditionalCells (h : s.Room (-A,x,0)) (χ N Q D d : ℝ) :=
  (∀ j < s.grid.k, ∀ i, RawConditional W χ N Q A (Real.sqrt (s.grid.t (j+1)))
      (h.doubleAlerts D d j i)) ∧
  ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j), t ≤ -β*A →
    ∀ p : UnitTorus, RawConditional W χ N Q A (Real.exp t)
      {z | Hot (h.contact hj ht) z p (Real.exp t) D d}

theorem conditional_cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ)
    {D d : ℝ} (hD : 0 < D) (hd : 0 < d) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), q.δ ≤ β → 103 < m.H → Alarm.Family m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {x : Trajectory.Body} (h : s.Room (-A,x,0)),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ConditionalCells h κ N Q D d := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  have hH : 0 ≤ max 0 Q + 2+1 := by have := le_max_left 0 Q; linarith
  let ζ₀ : Spatial.Deep.Depth := ⟨max 0 Q + 2+1,by linarith only [le_max_left 0 Q]⟩
  have hz : 0 ≤ 64*ζ₀.val := mul_nonneg (by norm_num) hH
  filter_upwards [Alarm.OffBall.clipping W φ hz, Alarm.OffBall.clipping W φ hH,
    eventually_gt_atTop (0:ℝ)] with B hp hmain hb
  intro q m hδ hh b
  filter_upwards [all_peak_crop W φ m hb b (ζ₀:=ζ₀) hp hh hδ hu hD (half_pos hd),
    all_raw_crop W φ m hb b hH hmain hT hh hδ hu] with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  obtain ⟨δ,hδ,ho⟩ := hj
  obtain ⟨κ,hκ,hm⟩ := hj'
  obtain ⟨M,hM,hcover⟩ := right_trigger (W:=W) (φ:=φ) (B:=B) q hD hd
  let L := M+D+1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨χ,hχ,hl,hr,hbudget⟩ := double_budget hκ hδ (max 0 Q+2)
    ((2*(L+2)+1)^4) (by positivity)
  refine ⟨χ,hχ,?_⟩
  filter_upwards [ho,hm,hbudget,Cloud.eventual_product hχ N Q,Cloud.eventual_cluster hχ Q,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*Real.pi/β),
    late_terminal (W:=W) (φ:=φ) (m:=m) (B:=B) hu] with A hcrop hmask hcost hprod hc hA hπ hlate
  intro s x h hx hf
  constructor
  · intro j hj i y U hU
    let t := s.grid.logPoint (j+1)
    have ht : t ∈ s.grid.arc j := s.grid.arc_right j
    have ht' : t ∈ s.grid.arc (j+1) := ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩
    have hs : Real.exp t = Real.sqrt (s.grid.t (j+1)) := by
      unfold t
      rw [Mesh.logPoint,min_eq_left hj,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
    have h₀ : t ≤ -β*A := (s.grid.logPoint_mono hj).trans_eq (final_radius (s.sample 0))
    have ht₀ : Alarm.Thermal.Slender t := by
      refine ⟨Real.exp_le_one_iff.mpr (h₀.trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)),?_⟩
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀) (by positivity)) ?_
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [(div_le_iff₀ q.beta).mp hπ,Real.add_one_le_exp (β*A)]
    let p := (s.grid.tiles j).center i
    have hsub := h.double_left hD hd hj i hM (by
      have hh := hcover h hj ht ht' hs.symm ht₀ p
      rw [hs] at hh
      try dsimp only
      rw [rightAlerts,dif_pos hj,heatAlerts,dif_pos hj]
      exact hh)
    have he := h.double_meas (D:=D) (d:=d) j hj i
    have hp : ∀ F, MeasurableSet[(rawInfo W U).space] F →
        (ν₀).real (h.doubleAlerts D d j i ∩ F) ≤
          Real.exp (-χ*A)*(ν₀).real F + Real.exp (-(max 0 Q + 2)*A) := by
      intro F hF
      have hFκ : MeasurableSet[(rawInfo W (Metric.closedBall y (κ*Real.sqrt (s.grid.t (j+1))))).space] F :=
        rawInfo_mono (hU.trans (Metric.closedBall_subset_closedBall
          (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _)))) F hF
      have hFδ : MeasurableSet[(rawInfo W (Metric.closedBall y (δ*Real.exp t))).space] F := by
        rw [hs]
        exact rawInfo_mono (hU.trans (Metric.closedBall_subset_closedBall
          (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)))) F hF
      have hm := h.near_trigger_crop hj (hmask h hx hf) hL p y hFκ
      have hpre := hcrop h hx hf hj ht p y F hFδ
      try dsimp only at hpre
      rw [hs] at hpre
      have hpre' : (ν₀).real (h.heatAlerts D (d/2) j i ∩ F) ≤
          Real.exp (-δ*A)*(ν₀).real F + Real.exp (-(max 0 Q+2+1)*A) := by
        rw [heatAlerts,dif_pos hj]
        refine hpre.trans (add_le_add le_rfl ?_)
        have hz' : max 0 Q+2+1 ≤ 48*ζ₀.val := by change max 0 Q+2+1 ≤ 48*(max 0 Q+2+1);linarith
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz') s.pos.le)
      have hh := Set.inter_subset_inter hsub (Set.Subset.refl F)
      rw [Set.union_inter_distrib_right] at hh
      exact (measureReal_mono hh).trans (((measureReal_union_le _ _).trans
        (add_le_add hm hpre')).trans (hcost measureReal_nonneg))
    exact ⟨hc (rawInfo W U).le he hp,hprod (rawInfo W U).le he hp⟩
  intro j t hj ht ht' p y U hU
  let E := {z | Hot (h.contact hj ht) z p (Real.exp t) D d}
  have he : MeasurableSet E := hot_measurable _ _ _ _ _
  have hs : ∀ F, MeasurableSet[(rawInfo W U).space] F →
        (ν₀).real (E ∩ F) ≤ Real.exp (-χ*A)*(ν₀).real F + Real.exp (-(max 0 Q + 2)*A) := by
    intro F hF
    obtain ⟨i,hi,ht₀,hslot⟩ := pre_index (first_before_last hA (hlate (s:=s))) hj ht ht'
    have hFd : MeasurableSet[(rawInfo W (Metric.closedBall y (δ*Real.exp t))).space] F :=
      rawInfo_mono (hU.trans (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le))) F hF
    have hpre := hcrop h hx hf hi ht₀ p y F hFd
    have hpre' : (ν₀).real ({z | Hot (h.contact hi.le ht₀) z p (Real.exp t) D (d/2)} ∩ F) ≤
        Real.exp (-δ*A)*(ν₀).real F + Real.exp (-(max 0 Q+2+1)*A) := by
      refine hpre.trans (add_le_add le_rfl ?_)
      have hz' : max 0 Q+2+1 ≤ 48*ζ₀.val := by change max 0 Q+2+1 ≤ 48*(max 0 Q+2+1);linarith
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz') s.pos.le)
    refine le_trans ?_ (hcost measureReal_nonneg)
    rcases hslot with h₁|⟨h₁,h₂⟩
    · subst j
      refine (measureReal_mono ?_).trans (hpre'.trans (le_add_of_nonneg_left ?_))
      · rintro z ⟨⟨u,hu,hv,he'⟩,hz⟩
        exact ⟨⟨u,hu,hv,(half_lt_self hd).trans he'⟩,hz⟩
      exact mul_nonneg (by positivity) (add_nonneg
        (mul_nonneg (Real.exp_pos _).le measureReal_nonneg) (Real.exp_pos _).le)
    subst j
    have hFκ : MeasurableSet[(rawInfo W (Metric.closedBall y (κ*Real.sqrt (s.grid.t (i+1))))).space] F := by
      rw [h₂]
      exact rawInfo_mono (hU.trans (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le))) F hF
    have hm₀ := h.near_trigger_crop hi (hmask h hx hf) hL p y hFκ
    have hm := le_trans (measureReal_mono (Set.inter_subset_inter
      (show h.nearTrigger i p M (Real.sqrt (s.grid.t (i+1))) ⊆
        h.nearTrigger i p L (Real.sqrt (s.grid.t (i+1))) by
        rintro z ⟨u,hu,hh⟩
        exact ⟨u,hu.trans (mul_le_mul_of_nonneg_right
          (by unfold L; linarith only [hD]) (Real.sqrt_nonneg _)),hh⟩)
          (Set.Subset.refl F))) hm₀
    rw [h₂] at hm
    have hs₀ : Alarm.Thermal.Slender t := by
      refine ⟨Real.exp_le_one_iff.mpr (ht'.trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le)),?_⟩
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht') (by positivity)) ?_
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [(div_le_iff₀ hβ).mp hπ,Real.add_one_le_exp (β*A)]
    have hh := Set.inter_subset_inter (hcover h hi ht₀ ht h₂ hs₀ p) (Set.Subset.refl F)
    rw [Set.union_inter_distrib_right] at hh
    exact (measureReal_mono hh).trans ((measureReal_union_le _ _).trans (add_le_add hm hpre'))
  exact ⟨hc (rawInfo W U).le he hs,hprod (rawInfo W U).le he hs⟩
end Critical.Shield.Method.Vary.Gauge.Room
end
