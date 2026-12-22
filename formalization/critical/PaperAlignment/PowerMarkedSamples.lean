import PaperAlignment.PowerMarkedColumns
import Critical.AnnulusPowerActual

/-! The two marked columns and the full history are controlled on one event. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedSamplesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- The good event at a fixed time is chosen before the number of noise coordinates.
The endpoint and the intermediate sites use the same moment estimates. -/
theorem marked_samples {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → k = s.grid.firstFace t → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
          ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
            h.MarkedColumns n k z (h.contact hk ht) κ (Real.exp t) C (gradientSize A θ) := by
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
  obtain ⟨b₀,hb₀,hmark⟩ := marked_eighth (Ω:=Ω) q
  filter_upwards [hin,hfixed,terminal_samples16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc]
    with R hr₁ hr hr'
  filter_upwards [hr₁,hr,hr'] with J hj₁ hj hj'
  intro θ hθ hu
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hj
  obtain ⟨κ,hk,hκ,hw⟩ := hj' hθ hu n
  let d := max (radiusFactor16 φ B) (κ/b₀)
  have hd₀ : radiusFactor16 φ B ≤ d := le_max_left _ _
  have hd : 1 ≤ d := (le_max_left _ _).trans hd₀
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hlo : 0 < κ/d := by positivity
  have hhi : κ/d ≤ κ := div_le_self hk.le hd
  have hd₁ : κ/d ≤ b₀ :=
    (div_le_iff₀ hd').mpr (by rw [mul_comm];exact (div_le_iff₀ hb₀).mp (le_max_right _ _))
  refine ⟨C,κ/d,hC,hlo,?_⟩
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [h,hw,beam_charges16 W φ m B K n hγ hc hC hξ hk hκ hm hθ hu,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (1/β),
    hj₁,hmark hθ hu, base_arc16 (hsc J) (inputPower_pos hθ 0) (show 0 < heatConst+1
      by linarith only [heat_const_nonneg]),eventually_ge_atTop (2*Real.pi/β)]
    with A he hw hcost hA hb hv hmark' hbase hπ
  intro s x h l hl t ht hy hface hx hf
  have hlog := face_before_end hB hy hface
  obtain ⟨E,hE,hp,hp'⟩ := he h hl hlog hx hf
  obtain ⟨F,hF,hμ,hz⟩ := hw h hl ht hy hface hx hf
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp hb
  obtain ⟨hu₀,_,hu₂,_⟩ := h.pulse_scale hl ht hy hface hβ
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
  intro n₀ hn₀
  have hq := hcost h hl (by simp) (pulse_strength hx hA).2 n₀ hn₀
  filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae hq] with z hzs hz' hnot
  have hrows := fun {κ' : ℝ} (hh : 0 < κ') (hu : κ' ≤ κ) => hz z (fun h => hnot (.inl (.inr h))) hh hu
  obtain ⟨h₁,h₂,h₃⟩ := hz' hzs (hp' z (fun h => hnot (.inl (.inl h))))
    (hrows hk le_rfl).1 hd (Real.exp_pos _) hu₀ hu₂ ((h.first_radius16 hB ht).trans (mul_le_mul_of_nonneg_right hd₀ (Real.exp_pos _).le))
  exact ⟨h₁,h₂,h₃ _,hmark' h hl ht hs₀ hd₁ z (hg' z (fun he => hnot (.inr he)))⟩
variable {h}
open private jump_gain from Critical.AnnulusFreeCrudeGood

theorem joint_marked {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ : ℝ}, 0 < δ →
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → A ≤ 2*N →
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {t : ℝ} (y : s.Shot t),
      t ≤ -β*A → (-A,x,0) ∈ Plate β J A → 0 < x.2.1 →
      Through (s.sample x) P (-β*A) (2*R) → h.data.i.ε * φ.radius ≤ Real.exp t →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
          h.GlobalMarked n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) ∧
          h.LocalMarked n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (marked_samples g hB family hT hh hδ hβ)] with R hj
  filter_upwards [ht.eventually hj] with J hdata
  intro δ hd
  let θ := min δ 1
  have hθ : 0 < θ := lt_min hd zero_lt_one
  obtain ⟨C,c,hC,hc,h₀⟩ := hdata hθ (min_le_right _ _)
  have hk : 0 < c/8 := by positivity
  refine ⟨c/8,hk,?_⟩
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (h₀.and (gradient_budget q.setup φ hk hθ C 1))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1/β),eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).eventually
      (eventually_ge_atTop (Real.exp (4*(c/8))))] with N hn hn' hN hex
  intro A ha ha' s x h t y hy hP hg hrun hε k
  obtain ⟨ht',_,_,_,hG,_,hcol,_⟩ := hT' A (hn.trans ha)
  have hx : Trajectory.Body.Safe β (2*J) A x := by
    have h₁ : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at h₁
  obtain ⟨E,hE,hμ,hz⟩ := ht' h y.bound y.arc hy rfl hx hrun
  refine ⟨E,hE,hμ,?_⟩
  intro n hn₀
  letI : NeZero n := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hn₀)⟩
  have hb : 1 ≤ β*A := (div_le_iff₀' q.beta).mp (hn'.trans ha)
  obtain ⟨hu₀,hu₁,hu₂,_⟩ := h.pulse_scale y.bound y.arc hy rfl hb
  have hr := Real.exp_pos t
  have hs := hu₂.trans (le_mul_of_one_le_left hr.le (by norm_num : (1:ℝ) ≤ 2))
  filter_upwards [hz n hn₀,ae_restrict_mem (h.safe_meas y.bound),ae_restrict_of_ae
    (h.local_marked n y.bound),ae_restrict_of_ae (h.global_marked n y.bound)] with z hz' hsafe hjump hall he
  obtain ⟨hcharge⟩ := (hz' he).charges y.bound hr hu₀ hu₁ hs hε hc hg.le hC hG hcol
  have hgain := jump_gain hd hθ (min_le_left _ _) hN ha ha' hg.le hex
  have hnn := mul_nonneg hg.le (pow_nonneg hG 3)
  exact ⟨hall hsafe _ hk hr hu₁ hnn
    ((le_mul_of_one_le_left hnn (Real.one_le_exp_iff.mpr (by positivity))).trans hgain) hcharge,
    (hjump hsafe _ hk hr hu₁ hnn hcharge).mono hgain⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

