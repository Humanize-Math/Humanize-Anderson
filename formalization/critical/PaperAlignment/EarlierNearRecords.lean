import PaperAlignment.EarlierNearFace
import PaperAlignment.EarlierNearPairFee
import PaperAlignment.PowerMarkedRecords

/-! Common high-probability records at the ordinary physical heat time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierMotionRecordsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel


structure MotionRecord (h : s.Room w) {t : ℝ} (y : MarkSite s t) (l J : ℕ) (z : ℕ → Ω)
    (K γ c C ξ κ N : ℝ) : Prop where
  feedback : h.FeedbackSample y.bound l J z K γ c C ξ κ N
  profile : MotionColumns (h.contact y.bound y.arc) z κ (Real.exp t) (gradientSize N 1) N

theorem earlier_records {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∀ {ρ : ℝ}, 0 < ρ →
    ∃ (n : ℕ) (γ c C κ : ℝ), 0 < γ ∧ 0 < c ∧ 0 ≤ C ∧ 0 < κ ∧ κ ≤ ρ ∧
      0 < m.C ∧ 2*κ*m.C ≤ 1 ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {t : ℝ} (y : MarkSite s t),
        t ≤ -β*A → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
          ∀ l : ℕ, y.k < l → ∀ᵐ z ∂(ν₀).restrict (h.safe y.k), z ∉ E →
            h.MotionRecord y l n z K γ c C (max 0 (historyExponent m+22)) κ (A^θ) := by
  obtain ⟨hc,hpow⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) g.spatial_plus hT hh hδ hβ
  have hK : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have hs : DecisionJets W φ m B := sensor_jets W φ m B
  have hloc := g.localized
  have hfixed := Room.charged_horizon W φ m hB family K hc hT hh hδ hβ hs hK hloc
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  filter_upwards [hfixed,earlier_face16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc]
    with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  intro θ hθ hu ρ hρ
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hj
  obtain ⟨b,hb,hb',hw⟩ := hj' hθ hu n
  let κ := min b ρ
  have hk : 0 < κ := lt_min hb hρ
  have hk₁ : κ ≤ b := min_le_left _ _
  have hκ : 2*κ*m.C ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk₁ (by norm_num : (0:ℝ) ≤ 2)) hm.le).trans hb'
  let d := radiusFactor16 φ B
  have hd : 1 ≤ d := le_max_left _ _
  refine ⟨n,γ,c,C,κ,hγ,hc,hC,hk,min_le_right _ _,hm,hκ,?_⟩
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [h,hw,beam_charges16 W φ m B K n hγ hc hC hξ hk hκ hm hθ hu,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (1/β)]
    with A he hw hcost hA hb
  intro s x h t y hy hx hf
  let l := y.k
  have hl := y.bound
  have ht := y.arc
  have hface := y.before
  have hlog := hface
  obtain ⟨E,hE,hp,hp'⟩ := he h hl hlog hx hf
  obtain ⟨F,hF,hμ,hz⟩ := hw h hl ht hy hface hx hf
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp hb
  obtain ⟨hu₀,_,hu₂,_⟩ := h.mark_scale hl ht hy hface hβ
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  refine ⟨E ∪ F,hE.union hF,?_,?_⟩
  · let z := plateDepth (frozenExponent q m.H K)
    refine (measureReal_union_le _ _).trans ((add_le_add hp hμ).trans ?_)
    have hl : 4 ≤ Real.exp (4*A) := by linarith only [hA,Real.add_one_le_exp (4*A)]
    have he : 256*(frozenExponent q m.H K+12) ≤ z.val := le_max_right _ _
    change 3*Real.exp (-(5*z.val)*A) + Real.exp (-(5*z.val)*A) ≤ _
    rw [show (3:ℝ)*Real.exp (-(5*z.val)*A)+Real.exp (-(5*z.val)*A) =
      4*Real.exp (-(5*z.val)*A) by ring]
    refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [s.pos,mul_le_mul_of_nonneg_right he s.pos.le,mul_nonneg hc' s.pos.le]
  have hh : MeasurableSet (h.safe l) := by
    rw [← (hs h hl).2.1]
    exact h.frozenSafe_meas hl
  intro n₀ hn₀
  have hq := hcost h hl (by simp) (pulse_strength hx hA).2 n₀ hn₀
  filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae hq,
    ae_restrict_of_ae (h.resolved_safe n₀ hl),
    ae_restrict_of_ae (h.expresses_safe (coord n₀) hl)] with z hzs hz' hres hformula hnot
  obtain ⟨hrows,hcols⟩ := hz z (fun he => hnot (.inr he)) hk hk₁
  have hpre := hp' z (fun he => hnot (.inl he))
  have hp := order_power s.pos.le θ n
  have hr := hrows
  rw [←hp.2] at hr
  obtain ⟨_,h₂,_⟩ := hz' hzs hpre hr hd (Real.exp_pos _) hu₀ hu₂ (h.first_radius16 hB ht)
  refine ⟨⟨hpre,hzs,hrows,hres hzs,?_,hformula hzs⟩,?_⟩
  · rw [←hp.1]
    exact h₂
  exact ⟨fun x => (hcols x).1,fun x => (hcols x).2.1,fun x => (hcols x).2.2⟩

end Room
end Gauge
end Critical.Shield.Method.Vary