import Critical.AnnulusFreeTrialInterior
import Critical.AnnulusPowerActual

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialMomentSamplesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem trial_samples {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      (hroom : ∀ᶠ u in 𝓝 w, s.Room u) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -A/100 → w ∈ Plate β J A → 1 ≤ w.2.1.2.1*A →
        Through (s.rolling (-w.1) w.2.1) P (-A/100) R →
        let h := hroom.self_of_nhds
        h.data.i.ε * φ.radius ≤ Real.exp t →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
          ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
            h.JumpColumns n k z (h.contact hk ht) κ (Real.exp t) C (gradientSize A θ) := by
  obtain ⟨hc,hpow⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) g.spatial_plus hT hh hδ hβ
  have hK : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have hs : DecisionJets W φ m B := sensor_jets W φ m B
  have hloc := g.localized
  have hfixed := Room.charged_bands W φ q hB (le_max_left 0 (historyExponent m+22))
    zero_lt_one K hK hloc family hc hT hh hδ hβ hgauge
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  filter_upwards [hfixed,interior_samples16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc hgauge]
    with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  intro θ hθ hu
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hj
  obtain ⟨κ,hk,hκ,hw⟩ := hj' hθ hu n
  let d := (1:ℝ)
  have hd : 1 ≤ d := le_rfl
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hlo : 0 < κ/d := by positivity
  have hhi : κ/d ≤ κ := div_le_self hk.le hd
  refine ⟨C,κ/d,hC,hlo,?_⟩
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [h,hw,beam_charges16 W φ m B K n hγ hc hC hξ hk hκ hm hθ hu,
    eventually_ge_atTop (100:ℝ)] with A he hw hcost hA
  intro s w hroom l hl t ht hy hx hg hf h hε
  have hlog := ht.1.trans hy
  obtain ⟨E,hE,hp,hp'⟩ := he hroom hl hx hlog (fun g => (hs g hl).1)
    (fun i hi t' hu ht' => hf i hi t' hu (ht'.trans hlog))
  obtain ⟨F,hF,hμ,hz⟩ := hw hroom hl ht hy hx hf
  have hu₀ : Real.exp t ≤ 1/2 := by
    refine (Real.exp_le_exp.mpr hy).trans ?_
    rw [neg_div,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith only [hA,Real.add_one_le_exp (A/100)])
  have hu₂ : Real.sqrt (s.grid.t l) ≤ Real.exp t := by
    apply (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (s.grid.pos _))).mp
    simpa only [Mesh.logPoint,min_eq_left hl] using ht.1
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hp hμ).trans (terminal_fee (by linarith only [hA]) hc')),?_⟩
  have hh : MeasurableSet (h.safe l) := by
    rw [← (hs h hl).2.1]
    exact h.frozenSafe_meas hl
  intro n₀ hn₀
  have hq := hcost h hl hx.1 hg n₀ hn₀
  filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae hq] with z hzs hz' hnot
  have hrows := fun {κ' : ℝ} (hh : 0 < κ') (hu : κ' ≤ κ) => hz z (fun h => hnot (.inr h)) hh hu
  obtain ⟨h₁,h₂,h₃⟩ := hz' hzs (hp' z (fun h => hnot (.inl h)))
    (hrows hk le_rfl).1 hd (Real.exp_pos _) hu₀ hu₂ (by simpa only [d,one_mul] using hε)
  exact ⟨h₁,h₂,h₃ _,fun y => ((hrows hlo hhi).2 y).1⟩


end Room
end Gauge
end Critical.Shield.Method.Vary
