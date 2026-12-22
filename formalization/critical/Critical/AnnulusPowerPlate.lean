import Critical.AnnulusPowerGather

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerSixteenPlateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem gather_plate16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Surface16 ζ₀ W φ m B)
    (hp : Clipping W φ (64*ζ₀.val) B) (K : ℝ) (hw : sensorWidth W φ m B K ≤ m.C)
    (hloc : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η C : ℝ}, 0 < η → 0 < C →
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
        {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        w ∈ Plate β J A → t ≤ -A/100 → (∀ {u} (d : s.Room u), d.AgreesAt j) → Through (s.rolling (-w.1) w.2.1) P t R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, hw.self_of_nhds.Gather16 hj ht z (A^η) C := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (gather16 W φ m hb hf hc hp K hw hloc hT hh hδ hu),eventually_gt_atTop 0]
    with R hr hr'
  filter_upwards [ht.eventually hr,eventually_gt_atTop 0] with J hJ hJ'
  intro η C hη hC
  obtain ⟨M,hd⟩ := eventually_atTop.mp hg
  filter_upwards [hJ hη hC,Gauge.account W φ m B,eventually_gt_atTop (64*(2*J)),eventually_ge_atTop M]
    with A he ha hl hm s w hw j t hj hx hP hy hag hf'
  refine hw.self_of_nhds.gather_closed16 (ha s) (Real.rpow_nonneg s.pos.le η) (Real.exp_pos _).le hj hx ?_
  refine (dense_modes hw hJ' hl hr' hP hf').mono ?_
  rintro u ⟨d,h₁,h₂,h₃,h₄⟩
  obtain ⟨v⟩ := hd _ (hm.trans h₁)
  have hy' : t < -β*(-u.1) := by
    have hh : -u.1 ≤ A+1 := by
      have h := Nat.lt_floor_add_one (-u.1)
      rw [h₂] at h
      exact h.le.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left hh q.beta.le,hy,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,s.large]
  obtain ⟨E,_,he',hh'⟩ := he d v hj hx h₁ h₂ hy' h₃ (hag d) h₄
  exact ⟨d,E,he',hh'⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
