import Critical.AnnulusPowerFirstFace
import Critical.AnnulusFreeGradientMeasured

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerSixteenTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

theorem terminal_samples16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
            h.SingleRows (h.contact hk ht) k n κ' (Real.exp t) A θ z := by
  intro ζ₀
  obtain ⟨b,hb,hb'⟩ := single_columns W φ m B hloc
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
  filter_upwards [horizon16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc] with R hr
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
  exact hb le_rfl h hk ht ht' hπ h₁ (h₂.trans (min_le_left _ _)) ((he z hz).rows h ht' hs₀)

theorem measured_moments16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hpow : Surface16 (plateDepth (frozenExponent q m.H K)) W φ m B) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    TerminalMoments W φ m B K := by
  unfold TerminalMoments
  intro c
  filter_upwards [terminal_samples16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc] with R hr
  filter_upwards [hr] with J hJ
  intro n
  obtain ⟨κ,hk,hκ,ha⟩ := hJ zero_lt_one le_rfl n
  refine ⟨κ,hk,hκ,?_⟩
  filter_upwards [ha] with A he s x h k hk' t ht hy hface hx hf
  obtain ⟨E,hE,hp,hh⟩ := he h hk' ht hy hface hx hf
  refine ⟨E,hE,hp,Eventually.of_forall ?_⟩
  intro z hz
  have hw := hh z hz hk le_rfl
  exact ⟨hw.1,fun x => (hw.2 x).1⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
