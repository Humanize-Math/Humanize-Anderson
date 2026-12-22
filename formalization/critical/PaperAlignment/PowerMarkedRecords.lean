import PaperAlignment.PowerMarkedFactor
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedRecordsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem marked_records {u : ℝ} (g : SensorSetup W φ m B K u)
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
          ∀ᵐ z ∂(ν₀).restrict (h.safe y.k), z ∉ E →
            h.MatchedSample y n z K γ c C (max 0 (historyExponent m+22)) κ (A^θ) := by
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
  obtain ⟨l₀,hsc,hin⟩ := (hpow.and
    (all_inward W φ m 2 (by norm_num) family hh hB hδ hβ hT)).exists
  obtain ⟨b₀,hb₀,hmark⟩ := paired_factor (Ω:=Ω) q
  filter_upwards [hin,hfixed,terminal_face16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc]
    with R hr₁ hr hr'
  filter_upwards [hr₁,hr,hr'] with J hj₁ hj hj'
  intro θ hθ hu ρ hρ
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hj
  obtain ⟨b,hb,hb',hw⟩ := hj' hθ hu n
  let κ := min (min b b₀) ρ
  have hk : 0 < κ := lt_min (lt_min hb hb₀) hρ
  have hk₁ : κ ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hk₂ : κ ≤ b₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hκ : 2*κ*m.C ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk₁ (by norm_num : (0:ℝ) ≤ 2)) hm.le).trans hb'
  let d := radiusFactor16 φ B
  have hd : 1 ≤ d := le_max_left _ _
  have hd' := zero_lt_one.trans_le hd
  have hlo : 0 < κ/d := by positivity
  have hhi : κ/d ≤ κ := div_le_self hk.le hd
  have hg : Tendsto (fun A => gradientSize A θ) atTop atTop :=
    tendsto_rpow_atTop (show 0 < θ/8/512 by positivity)
  refine ⟨n,γ,c,C,κ,hγ,hc,hC,hk,min_le_right _ _,hm,hκ,?_⟩
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [hg.eventually (gradient_allowance_wide q.setup (by positivity : 0 < κ/d/8) C d),
    h,hw,beam_charges16 W φ m B K n hγ hc hC hξ hk hκ hm hθ hu,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (1/β),
    hj₁,hmark hθ hu, base_arc16 (hsc J) (inputPower_pos hθ 0) (show 0 < heatConst+1
      by linarith only [heat_const_nonneg]),eventually_ge_atTop (2*Real.pi/β)]
    with A hallow he hw hcost hA hb hv hmark' hbase hπ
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
  have hv₀ := s.valid hx
  obtain ⟨G,hG,hg,hg'⟩ := hbase h hl ht hy hv₀ (hv _ (s.at_length x) hv₀) hf
  have hs₀ : Alarm.Thermal.Slender t := by
    refine ⟨by linarith only [hu₀],?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hb' := (div_le_iff₀ q.beta).mp hπ
    linarith only [hb',Real.add_one_le_exp (β*A)]
  refine ⟨(E ∪ F) ∪ G,(hE.union hF).union hG,?_,?_⟩
  · let z := plateDepth (frozenExponent q m.H K)
    have h' : (ν₀).real G ≤ Real.exp (-(5*z.val)*A) := hg.trans (Real.exp_le_exp.mpr
      (by linarith only [mul_nonneg (Spatial.Deep.depth_pos z).le s.pos.le]))
    refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hp hμ)) h').trans ?_)
    have hl : 5 ≤ Real.exp (4*A) := by linarith only [hA,Real.add_one_le_exp (4*A)]
    have he : 256*(frozenExponent q m.H K+12) ≤ z.val := le_max_right _ _
    change 3*Real.exp (-(5*z.val)*A) + Real.exp (-(5*z.val)*A) + Real.exp (-(5*z.val)*A) ≤ _
    rw [show (3:ℝ)*Real.exp (-(5*z.val)*A)+Real.exp (-(5*z.val)*A)+Real.exp (-(5*z.val)*A) =
      5*Real.exp (-(5*z.val)*A) by ring]
    refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [s.pos,mul_le_mul_of_nonneg_right he s.pos.le,mul_nonneg hc' s.pos.le]
  have hh : MeasurableSet (h.safe l) := by
    rw [← (hs h hl).2.1]
    exact h.frozenSafe_meas hl
  let n₀ := l+1
  have hn₀ := Nat.lt_succ_self l
  have hq := hcost h hl (by simp) (pulse_strength hx hA).2 n₀ hn₀
  filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae hq,
    ae_restrict_of_ae (h.resolved_safe n₀ hl),
    ae_restrict_of_ae (h.expresses_safe (coord n₀) hl),
    ae_restrict_of_ae (h.global_marked n₀ hl)] with z hzs hz' hres hformula hall hnot
  have hrows := (hz z (fun h => hnot (.inl (.inr h))) hk hk₁).1
  have hpre := hp' z (fun h => hnot (.inl (.inl h)))
  obtain ⟨h₁,h₂,h₃⟩ := hz' hzs hpre hrows hd (Real.exp_pos _) hu₀ hu₂ (h.first_radius16 hB ht)
  have hcol := hmark' h hl ht hs₀ hk₂ z (hg' z (fun he => hnot (.inr he)))
  have hp := order_power s.pos.le θ n
  refine ⟨⟨hpre,hzs,?_,hres hzs,?_,hformula hzs⟩,hcol,?_⟩
  · rw [← hp.2]
    exact hrows
  · rw [← hp.1]
    exact h₂
  rw [← hp.1]
  rw [← hp.1] at hcol
  have hnn : 0 ≤ gradientSize A θ := by have := s.pos; unfold gradientSize Tangent.FreeSum.localCap; positivity
  have hz₀ : h.MarkedColumns n₀ l z (h.contact hl ht) (κ/d) (Real.exp t) C (gradientSize A θ) :=
    ⟨h₁,h₂,h₃ _,fun x => (hcol.high x).relax (Real.exp_pos _)
      (by linarith only [hhi] : 4*(κ/d) ≤ 4*κ) hnn le_rfl⟩
  have hx' := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  have hx₀ : 0 ≤ (-A,x,(0:State)).2.1.2.1 := hx'.le
  obtain ⟨hcharge⟩ := hz₀.wide_charges h hl (Real.exp_pos t) hu₀ (h.true_arc_time hl ht)
    (hu₂.trans (le_mul_of_one_le_left (Real.exp_pos t).le (by norm_num))) (h.first_radius16 hB ht)
    hlo hx₀ hC hnn hd'.le hallow
  have h₀ := mul_nonneg hx₀ (pow_nonneg hnn 3)
  have he := hall hzs _ (by positivity : 0 < κ/d/8) (Real.exp_pos t)
    (h.true_arc_time hl ht) h₀ le_rfl hcharge
  intro p u
  exact (he p u).trans (mul_le_of_le_one_right (mul_nonneg h₀ (norm_nonneg _))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))))

end Room
end Gauge
end Critical.Shield.Method.Vary

