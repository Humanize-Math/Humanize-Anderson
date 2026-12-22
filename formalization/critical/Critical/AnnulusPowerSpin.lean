import Critical.AnnulusPowerBeams
import Critical.TangentDuoSpinLaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerSixteenSpinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Board Channel

theorem terminal_patterns16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hpow : Surface16 (plateDepth (frozenExponent q m.H K)) W φ m B) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K)
    (hfixed :
    let ξ := max 0 (historyExponent m+22)
    let ζ₀ := plateDepth (frozenExponent q m.H K)
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (γ c C : ℝ), 0 < γ ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k), s.grid.logPoint k < -β*A →
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 3 * Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, h.TightAt hk z n K γ c C ξ) :
    TerminalPatterns W φ m B K := by
  unfold TerminalPatterns
  intro c₀
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  filter_upwards [hfixed,terminal_samples16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc]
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
  refine ⟨C,κ/d,hC,hlo,le_trans ?_ hκ,?_⟩
  · gcongr
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [h,hw,beam_charges16 W φ m B K n hγ hc hC hξ hk hκ hm hθ hu,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (1/β)] with A he hw hcost hA hb
  intro s x h l hl t ht hy hface hx hf
  have hlog := face_before_end hB hy.le hface
  obtain ⟨E,hE,hp,hp'⟩ := he h hl hlog hx hf
  obtain ⟨F,hF,hμ,hz⟩ := hw h hl ht hy.le hface hx hf
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp hb
  obtain ⟨hu₀,_,hu₂,hu₃⟩ := h.pulse_scale hl ht hy.le hface hβ
  have hq := hcost h hl (by simp) (pulse_strength hx hA).2 _ hu₃
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hp hμ).trans (terminal_fee (by linarith only [hA]) hc')),?_⟩
  have hh : MeasurableSet (h.safe l) := by
    rw [← (hs h hl).2.1]
    exact h.frozenSafe_meas hl
  filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae hq] with z hzs hz' hnot
  have hrows := fun {κ' : ℝ} (hh : 0 < κ') (hu : κ' ≤ κ) => hz z (fun h => hnot (.inr h)) hh hu
  obtain ⟨h₁,h₂,h₃⟩ := hz' hzs (hp' z (fun h => hnot (.inl h)))
    (hrows hk le_rfl).1 hd (Real.exp_pos _) hu₀ hu₂ (h.first_radius16 hB ht)
  exact ⟨h₁,h₂,h₃,fun y => ((hrows hlo hhi).2 y).1⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
