import PaperAlignment.PowerSigmaGradient
import PaperAlignment.PowerMarkedWindow
import PaperAlignment.PowerMarkedFaceBound

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedFaceFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem marked_facesRatio {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → s.grid.logPoint k < -β*A → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
          ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
            h.MarkedColumnsRatio n k z (h.contact hk ht) κ (Real.exp t) C (gradientSize A θ) := by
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
  obtain ⟨b₀,hb₀,hmark⟩ := marked_eighthRatio (Ω:=Ω) q
  filter_upwards [hin,hfixed,terminal_face16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc]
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
    hj₁,hmark hθ hu, base_arc16 (hsc J) (inputPower_pos hθ 0) (show 0 < ratioConst+1
      by linarith only [ratio_const_nonneg]),eventually_ge_atTop (2*Real.pi/β)]
    with A he hw hcost hA hb hv hmark' hbase hπ
  intro s x h l hl t ht hy hface hx hf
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
  intro n₀ hn₀
  have hq := hcost h hl (by simp) (pulse_strength hx hA).2 n₀ hn₀
  filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae hq] with z hzs hz' hnot
  have hrows := fun {κ' : ℝ} (hh : 0 < κ') (hu : κ' ≤ κ) => hz z (fun h => hnot (.inl (.inr h))) hh hu
  obtain ⟨h₁,h₂,h₃⟩ := hz' hzs (hp' z (fun h => hnot (.inl (.inl h))))
    (hrows hk le_rfl).1 hd (Real.exp_pos _) hu₀ hu₂ ((h.first_radius16 hB ht).trans (mul_le_mul_of_nonneg_right hd₀ (Real.exp_pos _).le))
  exact ⟨h₁,h₂,h₃ _,hmark' h hl ht hs₀ hd₁ z (hg' z (fun he => hnot (.inr he)))⟩


end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedFaceBoundFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {h}
open private jump_gain from Critical.AnnulusFreeCrudeGood

theorem joint_marked_faceRatio {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ : ℝ}, 0 < δ →
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → A ≤ 2*N →
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {t : ℝ} (y : MarkSite s t),
      t ≤ -β*A → (-A,x,0) ∈ Plate β J A → 0 < x.2.1 →
      Through (s.sample x) P (-β*A) (2*R) →
      let k := y.k
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
          h.GlobalMarkedRatio n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) ∧
          h.LocalMarkedRatio n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (marked_facesRatio g hB family hT hh hδ hβ)] with R hj
  filter_upwards [ht.eventually hj] with J hdata
  intro δ hd
  let θ := min δ 1
  have hθ : 0 < θ := lt_min hd zero_lt_one
  obtain ⟨C,c,hC,hc,h₀⟩ := hdata hθ (min_le_right _ _)
  have hk : 0 < c/8 := by positivity
  refine ⟨c/8,hk,?_⟩
  have hw : Tendsto (fun N => gradientSize N θ) atTop atTop :=
    tendsto_rpow_atTop (show 0 < θ/8/512 by positivity)
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (h₀.and
    (hw.eventually (gradient_allowance_wide q.setup hk C (radiusFactor16 φ B))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1/β),eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).eventually
      (eventually_ge_atTop (Real.exp (4*(c/8))))] with N hn hn' hN hex
  intro A ha ha' s x h t y hy hP hg hrun k
  obtain ⟨ht',hcol⟩ := hT' A (hn.trans ha)
  have hG : 0 ≤ gradientSize A θ := by
    have := s.pos
    unfold gradientSize Tangent.FreeSum.localCap
    positivity
  have hx : Trajectory.Body.Safe β (2*J) A x := by
    have h₁ : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at h₁
  obtain ⟨E,hE,hμ,hz⟩ := ht' h y.bound y.arc hy y.before hx hrun
  refine ⟨E,hE,hμ,?_⟩
  intro n hn₀
  letI : NeZero n := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hn₀)⟩
  have hb : 1 ≤ β*A := (div_le_iff₀' q.beta).mp (hn'.trans ha)
  obtain ⟨hu₀,hu₁,hu₂,_⟩ := h.mark_scale y.bound y.arc hy y.before hb
  have hr := Real.exp_pos t
  have hs := hu₂.trans (le_mul_of_one_le_left hr.le (by norm_num : (1:ℝ) ≤ 2))
  filter_upwards [hz n hn₀,ae_restrict_mem (h.safe_meas y.bound),ae_restrict_of_ae
    (h.local_markedRatio n y.bound),ae_restrict_of_ae (h.global_markedRatio n y.bound)] with z hz' hsafe hjump hall he
  have hd₀ : 0 ≤ radiusFactor16 φ B := zero_le_one.trans (le_max_left _ _)
  obtain ⟨hcharge⟩ := (hz' he).wide_charges h y.bound hr hu₀ hu₁ hs
    (h.first_radius16 hB y.arc) hc hg.le hC hG hd₀ hcol
  have hgain := jump_gain hd hθ (min_le_left _ _) hN ha ha' hg.le hex
  have hnn := mul_nonneg hg.le (pow_nonneg hG 3)
  exact ⟨hall hsafe _ hk hr hu₁ hnn
    ((le_mul_of_one_le_left hnn (Real.one_le_exp_iff.mpr (by positivity))).trans hgain) hcharge,
    (hjump hsafe _ hk hr hu₁ hnn hcharge).mono hgain⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedTapeFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar

/-- Exponential dependence on the agreement radius, including the
changes of every earlier decision for the two inputs. -/
theorem matched_marked_columnsRatio (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R : ℝ}, D*Real.exp t ≤ R →
      ∀ {z z' : ℕ → Ω}, matchOn j (m.restoredTape W φ h.data.i s.grid j z)
        (m.restoredTape W φ h.data.i s.grid j z') x R →
      let a := h.contact hj.le ht
      ‖markedColumnRatio a z x - markedColumnRatio a z' x‖ ≤ C*Real.exp (-(γ*(R/Real.exp t))) := by
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B hp
  obtain ⟨D,hD,hh⟩ := form_budget q.setup hM hθ
  obtain ⟨C,γ,hC,hγ,hf⟩ := drift_marked_columnsRatio q
  let L := Cascade.cost q.setup M 1
  have hL : 0 < L := Cascade.cost_pos q.setup hM zero_lt_one
  refine ⟨D,C*(1+L),min γ (θ/4),hD,by positivity,by positivity,?_⟩
  filter_upwards [hm] with A ha s w h j hj t ht hs x R hR z z' hx a
  have hr := Real.exp_pos t
  have hR' : 0 < R := (mul_pos (zero_lt_one.trans_le hD) hr).trans_le hR
  have hl := (s.grid.onArc hj.le ht).before
  change s.grid.t j ≤ time (-t) at hl
  rw [time,neg_neg] at hl
  have ht' := ht.2
  rw [Mesh.logPoint,min_eq_left hj] at ht'
  have hu : (Real.exp t)^2 ≤ s.grid.t (j+1) := by
    have hu := Real.exp_le_exp.mpr ht'
    rw [Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at hu
    exact (Real.le_sqrt hr.le (s.grid.pos _).le).mp hu
  obtain ⟨h₁,h₂⟩ := hh s.grid hj hr hl hR
  let e := L*Real.exp (-(θ/4*(R/Real.exp t)))
  have hb (u : UnitTorusDomain) (hu' : Screen.Supported u (testing (R/5) x)) :
      (Real.exp t)^2*‖s.potentialAt j w z (u:H)-s.potentialAt j w z' (u:H)‖ ≤ e*‖(u:H)‖ := by
    have hu'' : Screen.Supported u (testing (R/4) x) :=
      hu'.mono fun _ hv hc => hv (fun hv' => hc
        (Metric.closedBall_subset_closedBall (by linarith only [hR'] : R/5 ≤ R/4) hv'))
    refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
    exact ((ha h hj).potential hj hM hx h₁ hu'').trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have h₃ : dist x x ≤ R/240 := by rw [dist_self]; positivity
  have h₄ : 0 ≤ e := by unfold e;positivity
  rw [markedColumnRatio,markedColumnRatio,← smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg a.base_pos.le]
  refine (mul_le_mul (marked_base a) (hf h hj.le ht hs hR'.le h₃ h₄ hb)
    (norm_nonneg _) a.positive.le).trans ?_
  rw [show a.S = (Real.exp t)^2 from h.true_arc_time hj.le ht,
    show (Real.exp t)^2*(C*(Real.exp t)⁻¹^2*(Real.exp (-(γ*(R/Real.exp t)))+e)) =
      C*(Real.exp (-(γ*(R/Real.exp t)))+e) by field_simp]
  rw [mul_assoc C,add_mul,one_mul]
  have hs' : 0 ≤ R / Real.exp t := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs')))
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs')))
      hL.le)) hC.le

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedWindowFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


open Spatial.Fourth RealAxis.HeatSymbol

open Alarm.OffBall.Collar

theorem marked_boundRatio (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖markedColumnRatio a z x‖ ≤ ratioConst/β := by
  have ha := a.positive
  have hb := a.pos
  have hp := ratio_const_nonneg
  have he (x : UnitTorus) : ‖a.G z (ratioSource a x)‖ ≤ (ratioConst/β)/a.S := by
    have hc : ‖ratioSource a x‖ ≤ ratioConst/a.S^2 := by
      have hh := ratio_particle_bound a hu x
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
      exact (le_div_iff₀' (by positivity)).mpr hh
    refine ((a.G z).le_opNorm _).trans ((mul_le_mul (a.solve z).choose_spec.2 hc
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
    ring
  rw [markedColumnRatio,norm_smul,Complex.norm_real,Real.norm_of_nonneg a.base_pos.le]
  exact (mul_le_mul (marked_base a) (he x) (norm_nonneg _) ha.le).trans_eq (by field_simp;ring)

theorem marked_windowRatio (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {t : ℝ} (y : MarkSite s t), Alarm.Thermal.Slender t →
      ∀ {x x' : UnitTorus} {M : ℝ}, 0 ≤ M → dist x' x ≤ M*Real.exp t/8 →
      ∀ {z z' : ℕ → Ω}, h.sharedTape y.k z z' x (M*Real.exp t) →
      let a := h.contact y.bound y.arc
      Real.exp (γ*M)^4 * ‖markedColumnRatio a z x' - markedColumnRatio a z' x'‖ ≤ C := by
  obtain ⟨D,C,γ,hD,hC,hγ,hv⟩ := matched_marked_columnsRatio W φ m B hp
  let L := 2*(ratioConst/β)
  have hl : 0 ≤ L := by have := ratio_const_nonneg;have := q.beta;unfold L;positivity
  refine ⟨max C (Real.exp (γ*D)*L),γ/8,hC.trans_le (le_max_left _ _),by positivity,?_⟩
  filter_upwards [hv] with A hv s w h t y hs x x' M hm hx z z' hh a
  have hr := Real.exp_pos t
  rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(γ/8*M) = γ*(M/2) by norm_num;ring]
  by_cases hd : D ≤ M/2
  · have hj : y.k < s.grid.k := by
      by_contra! hle
      have hh := y.before
      have he := s.grid.logPoint_mono hle
      rw [show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at he
      exact (not_le_of_gt hh) he
    have hu : h.sharedTape y.k z z' x' (M/2*Real.exp t) :=
      matchOn.shrink hh (by linarith only [hx,mul_nonneg hm hr.le])
    have hn := hv h hj y.arc hs (mul_le_mul_of_nonneg_right hd hr.le) hu
    rw [mul_div_cancel_right₀ _ hr.ne'] at hn
    refine (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (le_trans ?_ (le_max_left _ _))
    rw [Real.exp_neg]
    exact le_of_eq (by field_simp)
  have hu : a.S ≤ 1 := (h.true_arc_time y.bound y.arc).le.trans (pow_le_one₀ hr.le hs.1)
  have he := norm_sub_le (markedColumnRatio a z x') (markedColumnRatio a z' x')
  exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hd) hγ.le))
    (he.trans ((add_le_add (marked_boundRatio a z hu x') (marked_boundRatio a z' hu x')).trans_eq
      (two_mul _).symm)) (norm_nonneg _) (Real.exp_pos _).le).trans (le_max_right _ _)

end Room
end Gauge
end Critical.Shield.Method.Vary
end
