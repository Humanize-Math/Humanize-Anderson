import PaperAlignment.PowerPeakResult
import PaperAlignment.PowerPeakDrift
import PaperAlignment.PowerMicroEndRange
import PaperAlignment.PowerMicroCluster
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Critical.Shield.Method.Vary.Gauge.Shot Alarm.OffBall


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
open Metric

omit [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω] in
theorem double_budget {κ δ : ℝ} (hκ : 0 < κ) (hd : 0 < δ) (H C : ℝ) (hC : 0 ≤ C) :
    ∃ χ > 0, χ ≤ κ ∧ χ ≤ δ ∧ ∀ᶠ A in atTop, ∀ {X : ℝ}, 0 ≤ X →
      C*(Real.exp (-κ*A)*X+Real.exp (-(H+1)*A)) +
        (Real.exp (-δ*A)*X+Real.exp (-(H+1)*A)) ≤
      Real.exp (-χ*A)*X+Real.exp (-H*A) := by
  let χ := min (κ/2) (δ/2)
  have hc : 0 < χ := lt_min (half_pos hκ) (half_pos hd)
  have h₁ : χ ≤ κ/2 := min_le_left _ _
  have h₂ : χ ≤ δ/2 := min_le_right _ _
  have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)
  refine ⟨χ,hc,by linarith,by linarith,?_⟩
  filter_upwards [he.eventually (eventually_ge_atTop (C+1)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (C+1)),eventually_ge_atTop (0:ℝ)]
    with A ha hb hA X hX
  have hp : Real.exp (-κ*A) ≤ Real.exp (-(2*χ)*A) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [h₁]) hA)
  have hq : Real.exp (-δ*A) ≤ Real.exp (-(2*χ)*A) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [h₂]) hA)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hp hX) le_rfl) hC) (add_le_add
    (mul_le_mul_of_nonneg_right hq hX) le_rfl)).trans ?_
  have h₃ : (C+1)*Real.exp (-(2*χ)*A) ≤ Real.exp (-χ*A) := by
    refine (mul_le_mul_of_nonneg_right (show C+1 ≤ Real.exp (χ*A) from ha)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add];congr 1;ring
  have h₄ : (C+1)*Real.exp (-(H+1)*A) ≤ Real.exp (-H*A) := by
    refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add];congr 1;ring
  linarith only [mul_le_mul_of_nonneg_right h₃ hX,h₄]

omit [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω] in
theorem first_before_last (hA : 1 ≤ A)
    (hlate : A^28*s.startTime < Real.exp (-β*A)^2) : 0 < s.grid.k := by
  refine early_slot (s:=s) (Nat.zero_le _) (s.grid.arc_left 0) ?_ hlate
  rw [Mesh.logPoint,Nat.zero_min,s.grid.start,Real.exp_log (Real.sqrt_pos.mpr s.startTime_pos),
    Real.sq_sqrt s.startTime_pos.le]
  exact le_mul_of_one_le_left s.startTime_pos.le (one_le_pow₀ hA)

omit [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pre_index (hk : 0 < s.grid.k) (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (ht' : t ≤ -β*A) :
    ∃ i < s.grid.k, t ∈ s.grid.arc i ∧
      (j = i ∨ (j = i+1 ∧ Real.sqrt (s.grid.t (i+1)) = Real.exp t)) := by
  rcases hj.eq_or_lt with he|hl
  · subst j
    let i := s.grid.k-1
    have hi : s.grid.k = i+1 := by unfold i;omega
    have hm : t = s.grid.logPoint s.grid.k := le_antisymm
      (ht'.trans_eq (show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)).symm) ht.1
    refine ⟨i,by omega,?_,.inr ⟨hi,?_⟩⟩
    · rw [hm,hi];exact s.grid.arc_right i
    rw [hm,Mesh.logPoint,min_self,← hi,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
  exact ⟨j,hl,ht,.inl rfl⟩
end Critical.Shield.Method.Vary.Gauge.Room
end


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
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial Spatial.PulsePeak Shot

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem T_clusters_kernel_closed (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ)
    {D d σ₀ : ℝ} (hD : 0 < D) (hd : 0 < d) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j), t ≤ -β*A →
          ∀ (p y : UnitTorus) (U : Set UnitTorus), U ⊆ Metric.closedBall y (κ*Real.exp t) →
          let E := {z | Hot (h.contact hj ht) z p (Real.exp t) D d}
          (ν₀).real {z | Real.exp (-Cloud.exponent κ*A) <
            ((Seed.product P : Measure (ℕ → Ω))[E.indicator (fun _ => (1:ℝ))|(rawInfo W U).space]) z}
              ≤ Real.exp (-Q*A) ∧
          Cloud.SmallConclusion ν₀ (rawInfo W U).space E A N Q := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  have hH : 0 ≤ max 0 Q + 2+1 := by have := le_max_left 0 Q; linarith
  let ζ₀ : Spatial.Deep.Depth := ⟨max 0 Q + 2+1,by linarith only [le_max_left 0 Q]⟩
  have hz : 0 ≤ 64*ζ₀.val := mul_nonneg (by norm_num) hH
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hz, Alarm.OffBall.clipping W φ hH,
    eventually_gt_atTop (0:ℝ)] with B hg hp hmain hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  filter_upwards [all_peak_crop W φ m hb b (ζ₀:=ζ₀) hp hh hδ hu hD (half_pos hd),
    all_raw_crop W φ m hb b hH hmain hT hh hδ hu] with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  obtain ⟨δ,hδ,ho⟩ := hj
  obtain ⟨κ,hκ,hm⟩ := hj'
  obtain ⟨M,hM,hcover⟩ := right_trigger (W:=W) (φ:=φ) (B:=B) q hD hd
  obtain ⟨χ,hχ,hl,hr,hbudget⟩ := double_budget hκ hδ (max 0 Q+2)
    ((2*(M+2)+1)^4) (by positivity)
  refine ⟨χ,hχ,?_⟩
  filter_upwards [ho,hm,hbudget,Cloud.eventual_product hχ N Q,Cloud.eventual_cluster hχ Q,
    eventually_ge_atTop ((1024/β)^2),eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*Real.pi/β),
    late_terminal (W:=W) (φ:=φ) (m:=m) (B:=B) hu] with A hcrop hmask hcost hprod hc hlarge hA hπ hlate
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro j t hj ht ht' p y U hU E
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
    have hm := h.near_trigger_crop hi (hmask h hx hf) hM p y hFκ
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
