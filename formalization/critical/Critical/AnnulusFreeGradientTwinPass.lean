import Critical.AnnulusFreeGradientTwinMerge
import Critical.AnnulusFreeGradientPoint
import Critical.AnnulusFreeGradientMatchedPost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientFreeTwinPassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

open Alarm.OffBall


open FreeSum


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem SingleData.sensor {n : ℕ} {κ : ℝ} (hj : j ≤ endIndex)
    (h : d.SingleData hj n κ) : d.SensorMoments hj n κ := by
  obtain ⟨E,hE,hμ,hz⟩ := h
  refine ⟨E,hE,hμ.trans (Real.exp_le_exp.mpr (by linarith only [s.pos])),?_⟩
  filter_upwards [hz] with z h₁ h₂ h₃
  obtain ⟨h₄,h₅⟩ := h₁ h₂ h₃
  exact ⟨h₄,fun x => (h₅ x).1⟩

theorem paired_rows_core (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ)
    (hcover : RestartCover W φ m B K)
    (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hE :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (γ c C : ℝ),
      0 < γ ∧ 0 < c ∧ 0 ≤ C ∧ ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
        ∀ {j}, j ≤ Tangent.Radii.count N A θ →
          d.TamePrefix j n K γ c C (max 0 (historyExponent m+22)))
    (hS :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ, ∀ᶠ N in atTop,
    ∀ {M A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j} (hj : j ≤ Tangent.Radii.count N A θ),
      ∀ {κ : ℝ}, 0 < κ → κ ≤ b → d.SingleData hj n κ)
    (hU : ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), w ∈ Plate β J A →
      ∀ {j} (hj : j < Tangent.Radii.count N A θ),
        ∀ t : UnitTorus, d.CloseColumns hj t)
    (hV :
    ∃ H b : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {θ κ : ℝ}, 0 < θ → θ ≤ 1/5000 →
    0 < κ → κ ≤ b → ∀ M : ℝ, ∀ᶠ N in atTop,
    ∀ {A J : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → ∀ {j} (hj : j < Tangent.Radii.count N A θ),
        ∀ t : UnitTorus, d.CloseReadings hj t K H κ) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), 0 ≤ w.2.1.2.1 → w.2.1.2.1 ≤ 1 →
      w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      (∀ j, ∀ hj : j ≤ Tangent.Radii.count N A θ, d.RowSource hj 3) ∧
        ∀ j, ∀ hj : j < Tangent.Radii.count N A θ, d.PointPatterns hj w.2.1.2.1 := by
  obtain ⟨b,hb,hS⟩ := hS
  obtain ⟨H,b',hH,hb',hV⟩ := hV
  let κ := min (min b b') (1/(2*m.C))
  have hm : 0 < m.C := m.size
  have hk : 0 < κ := lt_min (lt_min hb hb') (by positivity)
  have hk₁ : κ ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hk₂ : κ ≤ b' := (min_le_left _ _).trans (min_le_right _ _)
  have hκ : 2*κ*m.C ≤ 1 := by
    rw [show 2*κ*m.C = κ*(2*m.C) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2*m.C)).mp (min_le_right _ _)
  filter_upwards [gradient_geometry W φ m hB family K hcover hc hT hh hδ hβ hg,
    hE,patterns_of_pairs W φ m hB family K hcover hc hT hh hδ hβ hg,hS] with R hr hr' hw hs
  filter_upwards [hr,hr',hw,hs] with J hJ hL' hw hs
  obtain ⟨C₀,_,h⟩ := hJ
  obtain ⟨n,γ,c,C',hγ,hc',hC,hprefix⟩ := hL'
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp (h.and hprefix)
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  intro θ ht hu'
  have hu : θ ≤ 1 := hu'.trans (by norm_num)
  filter_upwards [hw n hγ hc' hC hξ hk hκ ht hu,hU ht hu'] with M hw hu₁
  filter_upwards [hw,gradient_budget q.setup φ hk ht C₀ 0,eventually_ge_atTop A₀,
    sensor_charges W φ m B K n hγ hc' hC hξ hk hκ m.size ht hu,hs ht hu n,hu₁,
    hV ht hu' hk hk₂ M,twin_rule W φ m B family K γ n hc' hC hξ hH hk ht hu] with
    N hw hn hn' hrates hsingle hcol hread hrule
  intro A s w d hgain hone hP hThrough
  obtain ⟨hN,_,hφ,hD,_,hp,_,_⟩ := hn
  obtain ⟨hgeo,hpre⟩ := h₀' A (hn'.trans d.fit.low)
  have hga : 1 ≤ w.2.1.2.1*A := by rw [mul_comm];exact d.origin_lower hP
  constructor
  · intro j hj
    have hraw := SingleData.sensor d hj (hsingle d hP hThrough hj hk hk₁)
    have hs := hrates d hga hP hj (hpre d hP hThrough hj)
    refine hraw.jump hj hs hgain hP hN hφ (hgeo d hP hThrough hj) hk hD hp ?_
    have hd : gradientSize N θ ≤ A := by
      refine le_trans ?_ d.fit.low
      unfold gradientSize localCap
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hN] : (1:ℝ) ≤ N)
        (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one N)
    exact (mul_le_of_le_one_left (pow_nonneg hD 3) hone).trans (pow_le_pow_left₀ hD hd 3)
  intro j hj
  have hp := hpre d hP hThrough hj.le
  refine hw d hgain hP hThrough hj hp (Eventually.of_forall fun t => ?_)
  exact d.observed_twins hj hp (hrates d hga hP hj.le hp)
    (hsingle d hP hThrough hj.le hk hk₁) (hrule d hga hP hj.le) (hcol d hP hj t) (hread d hP hj t)

end Board
end Gauge
end Critical.Shield.Method.Vary
