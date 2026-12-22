import PaperAlignment.PowerPeakCover
import PaperAlignment.PowerPeakField
import PaperAlignment.PowerPeakSeen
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
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Board.Green

theorem finite_crop (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {H : ℝ} (hM : 0 < M) (hJ : 0 ≤ J) (hD : 0 < D) (hd : 0 < d) (hH : 0 ≤ H) :
    ∃ χ > 0, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {R T : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R T →
      Through (s.sample x) P (-β*A) R →
      ∀ {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      Real.exp t^2 ≤ M*s.startTime →
      ∀ (p y : UnitTorus) (U : Set UnitTorus), U ⊆ Metric.closedBall y (χ*Real.exp t) →
      ∀ S, MeasurableSet[(rawInfo W U).space] S →
        (ν₀).real ({z | Hot (h.contact hj.le ht) z p (Real.exp t) D d} ∩ S) ≤
          Real.exp (-χ*A)*(ν₀).real S + Real.exp (-H*A) := by
  obtain ⟨C,E,hC,hE,hcost⟩ := micro_history W φ m B (by positivity : 0 ≤ H+1)
  obtain ⟨δ,a,K,hδ,ha,hsteps⟩ := finite_stability (W:=W) (φ:=φ) (B:=B) m hM hd hC.le hE.le
  obtain ⟨c,hc,hpeak⟩ := finite_hot_price W φ m B hM hJ hD (half_pos hd)
  refine ⟨min δ c,lt_min hδ hc,?_⟩
  filter_upwards [hcost,hpeak,eventually_ge_atTop (K:ℝ)] with A hρ' hpk hk
  intro s x h R T hx hi hf j t hj ht hτ p y U hU S hS
  obtain ⟨h₀,h₁,h₂⟩ := hsteps h hj ht hτ
  let ρ := δ*Real.exp t
  let V := Metric.closedBall y ρ
  have hρ : 0 < ρ := mul_pos hδ (Real.exp_pos _)
  have hu : U ⊆ V := hU.trans (Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le))
  obtain ⟨F,_,hprice,hgood⟩ := hρ' h hj.le hρ h₁ y
  have h₃ : (Board.insideRefresh W y ρ).real F ≤ Real.exp (-H*A) := by
    have hstep : 1 + (j:ℝ) ≤ Real.exp A :=
      (add_le_add le_rfl ((Nat.cast_le.mpr h₀).trans hk)).trans
        ((add_comm _ _).le.trans (Real.add_one_le_exp A))
    refine hprice.trans ((mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  let b := h.contact hj.le ht
  let event := {z | Hot b z p (Real.exp t) D d}
  let border := {z | Hot b z p (Real.exp t) D (d/2)}
  have hh : Indep (rawInfo W V).space (rawInfo W Vᶜ).space ν₀ := rawRead_indep W disjoint_compl_right
  have hv := Critical.Tangent.Even.Pieces.Twin.refreshed_bound (rawInfo W Vᶜ).le (rawInfo W V).le hh
    (rawInfo_mono hu S hS) (show MeasurableSet border from hot_measurable _ _ _ _ _)
    (show MeasurableSet event from hot_measurable _ _ _ _ _) MeasurableSet.empty (F:=F)
  have he : (ν₀).real (event ∩ S) ≤
      (ν₀).real S * (ν₀).real border + (Board.insideRefresh W y ρ).real F := by
    simp only [measureReal_empty,empty_inter,add_zero] at hv
    apply hv
    filter_upwards [hgood] with z hz hF _ _ h₄
    obtain ⟨u,hu₁,hu₂,hu₃⟩ := h₄
    refine ⟨u,hu₁,hu₂,?_⟩
    change d < entrySizeRatio b u (Real.exp t) z.1 at hu₃
    change d/2 < entrySizeRatio b u (Real.exp t) z.2
    have hl := h.field_peak hj ht hM hτ z.1 z.2 u
    have hs : 0 ≤ stableCharge q M := by unfold stableCharge; positivity
    have h₅ := hl.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hz hF) (sq_nonneg _)) hs).trans h₂))
    exact lt_of_not_ge (fun h₆ => (not_le_of_gt hu₃)
      (h₅.trans ((add_le_add h₆ le_rfl).trans_eq (add_halves d))))
  rw [mul_comm (Real.exp _)]
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg) h₃)
  exact (hpk h hx hi hf hj ht hτ p).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) s.pos.le))
end Critical.Shield.Method.Vary.Gauge.Room
end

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
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Board.Green

theorem all_peak_crop (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : Clipping W φ (64*ζ₀.val) B)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hD : 0 < D) (hd : 0 < d) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
      ∀ {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      ∀ p u : UnitTorus, 
      let E := {z | Hot (h.contact hj.le ht) z p (Real.exp t) D d}
      let I := rawInfo W (Metric.closedBall u (κ*Real.exp t))
      ∀ F, MeasurableSet[I.space] F →
        (ν₀).real (E ∩ F) ≤ Real.exp (-κ*A)*(ν₀).real F + Real.exp (-(48*ζ₀.val)*A) := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨l,hin⟩ := (all_inward W φ m 2 (by norm_num) family hh hB hδ hu hT).exists
  filter_upwards [late_crop W φ m hB family hc hh hδ hu hD hd,hin] with R hr hr'
  filter_upwards [hr,hr',eventually_ge_atTop (0:ℝ)] with J hJ hJ' hJ₀
  obtain ⟨κ,hκ,hpeak⟩ := hJ
  let L := max 1 (bufferPrice m φ B/κ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hd₀ := depth_pos ζ₀
  obtain ⟨δ,hδ₁,hsmall⟩ := finite_crop W φ m B (sq_pos_of_pos hL) hJ₀ hD hd
    (by positivity : 0 ≤ 48*ζ₀.val)
  refine ⟨min κ δ,lt_min hκ hδ₁,?_⟩
  filter_upwards [hpeak,hsmall,hJ'] with A hp hs ha
  intro s x h hx hf j t hj ht p y E I F hF
  have hh (v : ℝ) (hv : min κ δ ≤ v) :
      Real.exp (-v*A)*(ν₀).real F ≤ Real.exp (-(min κ δ)*A)*(ν₀).real F :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hv) s.pos.le)) measureReal_nonneg
  by_cases hb : s.buffer ≤ κ*Real.exp t
  · have hm : MeasurableSet[(rawInfo W (Metric.closedBall y (κ*Real.exp t))).space] F :=
      rawInfo_mono (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (min_le_left κ δ) (Real.exp_pos t).le)) F hF
    exact (hp h hx hf hj ht hb p y F hm).trans (add_le_add (hh κ (min_le_left _ _)) le_rfl)
  have hl : Real.exp t ≤ L*Real.sqrt s.startTime := by
    have hu := (not_le.mp hb).le.trans (buffer_constant s ((Nat.zero_le _).trans_lt hj))
    rw [← le_div_iff₀' hκ,mul_div_right_comm] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hτ : Real.exp t^2 ≤ L^2*s.startTime := (pow_le_pow_left₀ (Real.exp_pos _).le hl 2).trans_eq
    (by rw [mul_pow,Real.sq_sqrt s.startTime_pos.le])
  have hi := ha _ (s.at_length x) (s.valid hx)
  exact (hs h hx hi hf hj ht hτ p y _ (Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right (min_le_right κ δ) (Real.exp_pos _).le)) F hF).trans
      (add_le_add (hh δ (min_le_right _ _)) le_rfl)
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

theorem T_clusters_kernel (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ)
    {D d σ₀ : ℝ} (hD : 0 < D) (hd : 0 < d) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ κ > 0, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
          ∀ (p y : UnitTorus) (U : Set UnitTorus), U ⊆ Metric.closedBall y (κ*Real.exp t) →
          let E := {z | Hot (h.contact hj.le ht) z p (Real.exp t) D d}
          (ν₀).real {z | Real.exp (-Cloud.exponent κ*A) <
            ((Seed.product P : Measure (ℕ → Ω))[E.indicator (fun _ => (1:ℝ))|(rawInfo W U).space]) z}
              ≤ Real.exp (-Q*A) ∧
          Cloud.SmallConclusion ν₀ (rawInfo W U).space E A N Q := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  have hH : 0 ≤ max 0 Q + 2 := by have := le_max_left 0 Q; linarith
  let ζ₀ : Spatial.Deep.Depth := ⟨max 0 Q + 2,by linarith only [le_max_left 0 Q]⟩
  have hz : 0 ≤ 64*ζ₀.val := mul_nonneg (by norm_num) hH
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ hz,
    eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  filter_upwards [all_peak_crop W φ m hb b (ζ₀:=ζ₀) hp hh hδ hu hD hd] with R hr
  filter_upwards [hr] with J hj
  obtain ⟨κ,hκ,ho⟩ := hj
  refine ⟨κ,hκ,?_⟩
  filter_upwards [ho,Cloud.eventual_product hκ N Q,Cloud.eventual_cluster hκ Q,eventually_ge_atTop ((1024/β)^2)]
    with A hcrop hd hc hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro j t hj ht p y U hU E
  have he : MeasurableSet E := hot_measurable _ _ _ _ _
  have hm := (rawInfo W U).le
  have hs : ∀ F, MeasurableSet[(rawInfo W U).space] F →
        (ν₀).real (E ∩ F) ≤ Real.exp (-κ*A)*(ν₀).real F + Real.exp (-(max 0 Q + 2)*A) := by
    intro F hF
    refine (hcrop h hx hf hj ht p y F (rawInfo_mono hU _ hF)).trans (add_le_add le_rfl ?_)
    have hz' : max 0 Q+2 ≤ 48*ζ₀.val := by change max 0 Q+2 ≤ 48*(max 0 Q+2);linarith
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz') s.pos.le)
  exact ⟨hc hm he hs,hd hm he hs⟩

end Critical.Shield.Method.Vary.Gauge.Room
end
