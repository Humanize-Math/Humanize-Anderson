import Critical.AnnulusFreeGradientMeasured
import Critical.AnnulusFreeGradientHorizon

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGradientTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Channel Shot
namespace Room

local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2


open Board Shot.Backheat

theorem terminal_from_charges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (K : ℝ)
    (hm : 0 < m.C) (hfixed :
    let ξ := max 0 (historyExponent m+22)
    let ζ₀ := plateDepth (frozenExponent q m.H K)
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (γ c C : ℝ), 0 < γ ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k), s.grid.logPoint k < -β*A →
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 3 * Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, h.TightAt hk z n K γ c C ξ)
    (hu : TerminalMoments W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      t ≤ -β*A → l = s.grid.firstFace t → Trajectory.Body.Safe β J A x →
      Through (s.sample x) P (-β*A) R →
        h.TerminalPolynomial (h.contact hl ht) l (frozenExponent q m.H K) := by
  dsimp only at hfixed
  unfold TerminalMoments at hu
  dsimp only at hu
  filter_upwards [hfixed,hu] with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hj
  obtain ⟨κ,hk,hκ,hw⟩ := hj' n
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [h,hw,directional_rows W φ m B K n hγ hc hC hξ hk hκ hm,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (1/β)] with A he hw hcost hA hb
  intro s x h l hl t ht hy hface hx hf
  have hlog := face_before_end hB hy hface
  obtain ⟨E,hE,hp,hp'⟩ := he h hl hlog hx hf
  obtain ⟨F,hF,hμ,hz⟩ := hw h hl ht hy hface hx hf
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp hb
  obtain ⟨hu₀,hu₁,hu₂,hu₃⟩ := h.pulse_scale hl ht hy hface hβ
  obtain ⟨hgain,hga⟩ := pulse_strength hx hA
  have hq := hcost h hl (by simp) hgain hga _ hu₃
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hp hμ).trans (terminal_fee (by linarith only [hA]) hc')),?_⟩
  have hh : MeasurableSet (h.safe l) := by
    rw [← h.frozenSafe_eq hl]
    exact h.frozenSafe_meas hl
  filter_upwards [hz,ae_restrict_mem hh,ae_restrict_of_ae hq] with z hz hs hz' hnot p
  obtain ⟨h₁,h₂⟩ := hz (fun h => hnot (.inr h))
  exact h.heatLine_of_jump _ _ _ (hz' hs (hp' z (fun h => hnot (.inl h))) h₁
    _ _ (Real.exp_pos _) hu₀ hu₁ hu₂ h₂) p

end Room
end Gauge
end Critical.Shield.Method.Vary
