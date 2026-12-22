import Critical.OriginFieldRamp

/-! Initial samples are paid for by the same clipping, screening
and prefix estimates as the later measurements. The two independent
large constants are selected before the length threshold. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent Tangent.Radii
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open Alarm.Selection

def JetSafe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop :=
  ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u),
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) → Fit N A θ →
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    let h := hw.self_of_nhds
    h.Activation j (Real.exp (-β*A)) ∧ (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A)


theorem JetSafe.field (h : JetSafe W φ m B J R N) (hn : 100 ≤ N) :
    FieldSafe W φ m B J R N := by
  intro A θ s w hw hp hy p
  obtain ⟨hl,hu⟩ := h s hw hp hy p
  refine ⟨hl,hu.trans ?_⟩
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((hn.trans p.low).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

theorem jet_safe (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hclip : OffBall.Clipping W φ (crudePrice m + 2) (B/2))
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hp : Screens W φ m 2 B (crudePrice m + 13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, JetSafe W φ m B J R N := by
  obtain ⟨T,ht⟩ := hclip
  obtain ⟨G,hG⟩ := eventually_atTop.mp hg
  have h₄ := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 4)
  have h₂ := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [h₄.eventually (cores d hh hb hδ hu hT hp),
    h₄.eventually (active_cores (W := W) (φ := φ) d hh hb hδ hu hT),
    eventually_gt_atTop (0:ℝ)] with R hc ha hr
  filter_upwards [h₂.eventually hc,ha,eventually_gt_atTop (0:ℝ)] with J hc ha hj
  filter_upwards [hc,ha,eventually_gt_atTop (64*(2*J)),eventually_ge_atTop G,
    eventually_ge_atTop |q.setup.loss.K|,eventually_ge_atTop T]
    with N hc ha hn hG' hk hl
  intro A θ s w hw h₀ h₁ p j h
  obtain ⟨he,hf⟩ := initial_core hc ha (fun _ hm => hG _ (hG'.trans hm)) hw hj hn hr hu h₀ h₁ p
  refine ⟨he,?_⟩
  have hv : (supply P).real (changed φ (Seed.copy W 0) (B/2) h.data.i) ≤
      Real.exp (-(crudePrice m + 3)*A) := by
    have hu := h₀.1
    have hi : h.data.i.length = -w.1 := record_length h.pos w.2.1
    have hh := ht h.data.i (hl.trans (p.low.trans (hu.trans hi.ge))) h.data.size.strength
    refine hh.trans (Real.exp_le_exp.mpr ?_)
    rw [show crudePrice m+2+1 = crudePrice m+3 by ring]
    exact mul_le_mul_of_nonpos_left (hu.trans hi.ge)
      (by linarith only [crudePrice_ge m,abs_nonneg m.badRate])
  have hd : 1 ≤ crudePrice m + 2 := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  have ht'' : j ≤ s.grid.k := (s.scheduled p hu (Nat.zero_le _)).bound
  refine (h.safe_price ht'' (hk.trans p.low) hv hf).trans ?_
  exact Real.exp_le_exp.mpr (by rw [neg_mul,neg_le_neg_iff]; exact le_mul_of_one_le_left s.pos.le hd)

end Gauge
end Critical.Shield.Method.Vary
