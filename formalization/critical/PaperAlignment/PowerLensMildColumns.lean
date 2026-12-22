import PaperAlignment.PowerLensMildFace
import Critical.AnnulusFreeCrudeSamples
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildTerminalpowerSixteenTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Board

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
include uσ in
theorem mild_terminal_samples (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hpow : Surface16 (plateDepth (frozenExponent q m.H K)) W φ m B) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    let ζ₀ := plateDepth (frozenExponent q m.H K)
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∀ n : ℕ, ∃ κ : ℝ, 0 < κ ∧ 2*κ*m.C ≤ 1 ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → k = s.grid.firstFace t → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, ∀ {κ' : ℝ}, 0 < κ' → κ' ≤ κ →
            h.MildSingleRows hσ (h.contact hk ht) k n κ' (Real.exp t) A θ z := by
  intro ζ₀
  obtain ⟨b,hb,hb'⟩ := mild_single_columns hσ uσ W φ m B hloc
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  let κ := min b (1/(2*m.C))
  have hk : 0 < κ := by unfold κ; positivity
  have hκ : 2*κ*m.C ≤ 1 := by
    rw [mul_comm 2 κ,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [mild_horizon hσ W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc] with R hr
  filter_upwards [hr] with J hJ
  intro θ hθ hθ' n
  refine ⟨κ,hk,hκ,?_⟩
  have hχ := inputPower_pos hθ n
  filter_upwards [hJ hχ,hb' hθ hθ' n,eventually_ge_atTop (2*Real.pi/β)]
    with A ha hb hA s x h k hk t ht hy hface hx hf
  obtain ⟨E,hE,hp,he⟩ := ha h hk ht hy (face_before_end hB hy hface) hx hf
  have ht' : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le))
  have hπ : 2*Real.pi*Real.exp t ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hb := (div_le_iff₀ q.beta).mp hA
    linarith only [hb,Real.add_one_le_exp (β*A)]
  have hs₀ : A^(inputPower θ n) ≤ (A^(inputPower θ n))^8 :=
    le_self_pow₀ (Real.one_le_rpow (by linarith only [s.large]) hχ.le) (by decide)
  refine ⟨E,hE,hp,?_⟩
  intro z hz κ' h₁ h₂
  exact hb le_rfl h hk ht ht' hπ h₁ (h₂.trans (min_le_left _ _)) ((he z hz).mild_rows h hσ uσ ht' hs₀)
end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildColscrudeColumnsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ulMildColscrudeColumnsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulMildColscrudeColumnsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

open Spatial.Fourth

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
def MildJumpColumns (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β) (κ r C G : ℝ) : Prop :=
  (∃ d : ℝ, 1 ≤ d ∧ (k:ℝ) ≤ d ∧
    ThinPrefix s.grid (fun l => h.frozenMask l z) k (d+2) C) ∧
  h.EnergyBound (coord n) k (w.2.1.2.1*G) z ∧
  h.beamLedger n k z (κ/8) r (w.2.1.2.1*G) (4*r) ∧
  ∀ x, ScaledEighth (column a z (mul_pos hσ a.positive) x)
    x (4*κ) r G

variable {h} {C : ℝ}

open private local_scale_eighth from Critical.AnnulusFreeCrudeColumns

theorem MildJumpColumns.charges [NeZero n] (hz : h.MildJumpColumns hσ n k z a κ r C G)
    (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hs : Real.sqrt (s.grid.t k) ≤ 2*r) (hε : h.data.i.ε * φ.radius ≤ r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hp : columnAllowance q.setup (by positivity : 0 < κ/8) C G G ≤ G^3) :
    Nonempty (h.GradientCharges (coord n) k z a (mul_pos hσ a.positive)
      (κ/8) r (w.2.1.2.1*G^3/r^6) (fun x u => beams n x (2*r) u) (4*r)) := by
  obtain ⟨⟨d,hd,hd',ht⟩,hE,hL,hcol⟩ := hz
  have hk' : 0 < κ/8 := by positivity
  have h₁ := h.package_ready hj hk' hr hε (mul_nonneg hg hG) hE hL
  have h₂ := dimension_fee q.setup hk' hr hu ha hG hg hC (pow_nonneg hG 3) hp
  have h₃ := h.heated_gradient (coord n) hj hr hu hd hd' hC hs ht hk'
    (mul_nonneg q.setup.nonneg (mul_nonneg hg hG))
    (fun x => (local_scale_eighth (hcol x) hr
      (show 4*(κ/8) ≤ 4*κ by linarith only [hk])).heat hj hr hs (by positivity)) h₁ h₂
  rw [show 4*r/2 = 2*r by ring] at h₃
  exact h₃

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildSamplescrudeSamplesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
include uσ in
theorem mild_jump_samples {u : ℝ} (g : SensorSetup W φ m B K u)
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
            h.MildJumpColumns hσ n k z (h.contact hk ht) κ (Real.exp t) C (gradientSize A θ) := by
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
  filter_upwards [hfixed,mild_terminal_samples hσ uσ W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc]
    with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  intro θ hθ hu
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hj
  obtain ⟨κ,hk,hκ,hw⟩ := hj' hθ hu n
  let d := radiusFactor16 φ B
  have hd : 1 ≤ d := le_max_left _ _
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hlo : 0 < κ/d := by positivity
  have hhi : κ/d ≤ κ := div_le_self hk.le hd
  refine ⟨C,κ/d,hC,hlo,?_⟩
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [h,hw,beam_charges16 W φ m B K n hγ hc hC hξ hk hκ hm hθ hu,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (1/β)] with A he hw hcost hA hb
  intro s x h l hl t ht hy hface hx hf
  have hlog := face_before_end hB hy hface
  obtain ⟨E,hE,hp,hp'⟩ := he h hl hlog hx hf
  obtain ⟨F,hF,hμ,hz⟩ := hw h hl ht hy hface hx hf
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp hb
  obtain ⟨hu₀,_,hu₂,_⟩ := h.pulse_scale hl ht hy hface hβ
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hp hμ).trans (terminal_fee (by linarith only [hA]) hc')),?_⟩
  have hh : MeasurableSet (h.safe l) := by
    rw [← (hs h hl).2.1]
    exact h.frozenSafe_meas hl
  intro n₀ hn₀
  have hq := hcost h hl (by simp) (pulse_strength hx hA).2 n₀ hn₀
  filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae hq] with z hzs hz' hnot
  have hrows := fun {κ' : ℝ} (hh : 0 < κ') (hu : κ' ≤ κ) => hz z (fun h => hnot (.inr h)) hh hu
  obtain ⟨h₁,h₂,h₃⟩ := hz' hzs (hp' z (fun h => hnot (.inl h)))
    (hrows hk le_rfl).1 hd (Real.exp_pos _) hu₀ hu₂ (h.first_radius16 hB ht)
  exact ⟨h₁,h₂,h₃ _,fun y => ((hrows hlo hhi).2 y).1⟩


end Room
end Gauge
end Critical.Shield.Method.Vary
end

