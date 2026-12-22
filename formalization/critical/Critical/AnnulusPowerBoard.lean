import Critical.AnnulusPowerColumns
import Critical.TangentThermalSlotEvents

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardOrdinaryBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "rad" => Tangent.Radii.radius N A θ
local notation "i₀" => level s N θ j
local notation "D₄" => Real.exp (-256*((historyExponent m+65)*A))


open Alarm.OffBall Room
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem observed_single (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hw : sensorWidth W φ m B K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hs : Surface16 (plateDepth (frozenExponent q m.H K)) W φ m B)
    (hd : DecisionJets W φ m B)
    (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ, ∀ᶠ N in atTop,
    ∀ {M A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j} (hj : j ≤ Tangent.Radii.count N A θ),
      ∀ {κ : ℝ}, 0 < κ → κ ≤ b → d.SingleData hj n κ := by
  obtain ⟨b,hb,hb'⟩ := single_data W φ m B hL
  refine ⟨b,hb,?_⟩
  have ha := gather_plate16 W φ m hB family hs hc K hw hL hT hh hδ hβ hg
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually ha] with R hr
  filter_upwards [hr] with J hJ
  intro θ hθ hθ' n
  let χ := inputPower θ n
  have hχ : 0 < χ := inputPower_pos hθ n
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (hJ hχ pulseCost16_pos)
  filter_upwards [hb' hθ hθ' n,eventually_ge_atTop A₀,eventually_ge_atTop (2:ℝ)]
    with N hn hN h₂ M A w s d hp hc j hj κ hk hb''
  apply hn d hj hk hb''
  have he := s.scheduled d.fit d.small hj
  have hy := d.radius_upper hj
  obtain ⟨E,hE,hμ,ha⟩ := h₀' A (hN.trans d.fit.low) d.room he.bound he.arc hp hy
    (fun g => (hd g he.bound).1) (fun i hi t hu h => hc i hi t hu (h.trans hy))
  refine ⟨E,hE,hμ.trans ?_,?_⟩
  · have hf : 256*(frozenExponent q m.H K+12) ≤
        (plateDepth (frozenExponent q m.H K)).val := le_max_right _ _
    have hq : 256*(historyExponent m+65) ≤ 5*(plateDepth (frozenExponent q m.H K)).val := by
      rw [frozenExponent_eq] at hf ⊢
      linarith only [hf,mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hq s.pos.le])
  have ht : A^χ ≤ (N^χ)^8 := by
    refine (Real.rpow_le_rpow s.pos.le (show A ≤ N^2 by nlinarith only [d.fit.high,h₂]) hχ.le).trans ?_
    rw [← Real.rpow_natCast_mul (show 0 ≤ N by linarith),
      ← Real.rpow_mul_natCast (show 0 ≤ N by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le d.fit.positive.le (by push_cast;linarith)
  filter_upwards with z hz _
  have hx := (ha z hz).rows d.room.self_of_nhds (Real.exp_le_one_iff.mpr (hy.trans
    (by linarith only [s.pos] : -A/100 ≤ 0))) ht
  rw [Real.exp_log (d.fit.pos hj)] at hx
  exact hx

end Board
end Gauge
end Critical.Shield.Method.Vary
