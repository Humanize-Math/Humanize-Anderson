import PaperAlignment.ShapeMovedPowerGrid
import PaperAlignment.ShapeMovedGeometry
import PaperAlignment.ShapeMovedTwins
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedPoints_boardOrdinaryBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Alarm.Selection Alarm.OffBall.Source
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000
theorem shape_observed_single (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hw : shapeProbeWidth W q B m.H K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hc : SegmentClipping W φ ψ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R in atTop, ∀ J : ℝ,
    ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ, ∀ᶠ A in atTop,
    ∀ {M : ℝ}, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned r₀) (-A,x,0) A θ M),
      (-A,x,0) ∈ Plate β J A → Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
      ∀ {j} (hj : j ≤ Tangent.Radii.count A A θ),
      ∀ {κ : ℝ}, 0 < κ → κ ≤ b → d.SingleData hj n κ := by
  obtain ⟨b,hb,hb'⟩ := shape_single_data W m B hL
  refine ⟨b,hb,?_⟩
  have ha := segment_gather16 W φ ψ m hB family hc K hw hL hT hh hδ hβ
  filter_upwards [ha] with R hr
  intro J θ hθ hθ' n
  let χ := inputPower θ n
  have hχ : 0 < χ := inputPower_pos hθ n
  filter_upwards [hb' hθ hθ' n,hr (2*J) hχ pulseCost16_pos,eventually_ge_atTop (2:ℝ)]
    with A hn hA h₂ M F rₛ x d hp hc j hj κ hk hb''
  apply hn d hj hk hb''
  let s := F.pinned rₛ
  have he := s.scheduled d.fit d.small hj
  have hy := d.radius_upper hj
  have hg : Trajectory.Body.Safe β (2*J) A x := by simpa only [neg_neg] using hp.2.2
  obtain ⟨E,hE,hμ,ha⟩ := hA rₛ.property d.room.self_of_nhds he.bound he.arc (neg_neg A) hg hy hc
  refine ⟨E,hE,hμ.trans ?_,?_⟩
  · have hf : 256*(frozenExponent q m.H K+12) ≤
        (plateDepth (frozenExponent q m.H K)).val := le_max_right _ _
    have hq : 256*(historyExponent m+65) ≤ 5*(plateDepth (frozenExponent q m.H K)).val := by
      rw [frozenExponent_eq] at hf ⊢
      linarith only [hf,mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hq s.pos.le])
  have ht : A^χ ≤ (A^χ)^8 := by
    refine (Real.rpow_le_rpow s.pos.le (show A ≤ A^2 by nlinarith only [d.fit.high,h₂]) hχ.le).trans ?_
    rw [← Real.rpow_natCast_mul (show 0 ≤ A by linarith),
      ← Real.rpow_mul_natCast (show 0 ≤ A by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le d.fit.positive.le (by push_cast;linarith)
  filter_upwards with z hz _
  have hx := (ha z hz).rows d.room.self_of_nhds (Real.exp_le_one_iff.mpr (hy.trans
    (by linarith only [s.pos] : -A/100 ≤ 0))) ht
  rw [Real.exp_log (d.fit.pos hj)] at hx
  exact hx


theorem shape_paired_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hw : shapeProbeWidth W q B m.H K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hclip : SegmentClipping W φ ψ (restartPrice m K + 2) (B/2))
    (hsc : SegmentScreens W φ ψ m 2 B (restartPrice m K + 13))
    (hc : SegmentClipping W φ ψ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
    ∀ᶠ M in atTop, ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned r₀) (-A,x,0) A θ M), 0 ≤ x.2.1 → x.2.1 ≤ 1 →
      (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
      (∀ j, ∀ hj : j ≤ Tangent.Radii.count A A θ, d.RowSource hj 3) ∧
        ∀ j, ∀ hj : j < Tangent.Radii.count A A θ, d.PointPatterns hj x.2.1 := by
  obtain ⟨b,hb,hS⟩ := shape_observed_single W φ ψ m hB family K hw hL hc hT hh hδ hβ
  obtain ⟨H,b',hH,hb',hV⟩ := shape_twin_readings W φ ψ m B K family.profiles
  obtain ⟨hc',_⟩ := segment_joint_inputs W φ ψ m hB family hc hT hh hδ hβ
  have hE := shape_energy_prefix W φ ψ m hB family K hw hL hc' hT hh hδ hβ
  let κ := min (min b b') (1/(2*m.C))
  have hm : 0 < m.C := m.size
  have hk : 0 < κ := lt_min (lt_min hb hb') (by positivity)
  have hk₁ : κ ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hk₂ : κ ≤ b' := (min_le_left _ _).trans (min_le_right _ _)
  have hκ : 2*κ*m.C ≤ 1 := by
    rw [show 2*κ*m.C = κ*(2*m.C) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2*m.C)).mp (min_le_right _ _)
  filter_upwards [shape_gradient_geometry W φ ψ m hB family K hclip hsc hc' hT hh hδ hβ,
    hE,shape_patterns_of_pairs W φ ψ m hB family K hclip hsc hc' hT hh hδ hβ,hS] with R hr hr' hw hs
  intro J
  obtain ⟨C₀,_,h⟩ := hr J
  obtain ⟨n,γ,c,C',hγ,_,hc',hC,hprefix⟩ := hr' J zero_lt_one
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  intro θ ht hu'
  have hu : θ ≤ 1 := hu'.trans (by norm_num)
  filter_upwards [hw J n hγ hc' hC hξ hk hκ ht hu,shape_twin_columns W φ ψ m B family.profiles ht hu'] with M hw hu₁
  filter_upwards [hw,gradient_budget q.setup (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) hk ht C₀ 0,h.and hprefix,
    shape_sensor_charges W φ ψ m B K n hγ hc' hC hξ hk hκ m.size ht hu,hs J ht hu n,hu₁,
    hV ht hu' hk hk₂ M,shape_twin_rule W φ ψ m B family K γ n hc' hC hξ hH hk ht hu] with
    N hw hn hn' hrates hsingle hcol hread hrule
  intro F rₛ x d hgain hone hP hThrough
  obtain ⟨hN,_,hφ,hD,_,hp,_,_⟩ := hn
  obtain ⟨hgeo,hpre⟩ := hn'
  have hga : 1 ≤ x.2.1*N := by rw [mul_comm];exact d.origin_lower hP
  constructor
  · intro j hj
    have hraw := SingleData.sensor d hj (hsingle d hP hThrough hj hk hk₁)
    have hs := hrates rₛ.property d hga hP hj (hpre d hP hThrough hj)
    refine hraw.jump hj hs hgain hP hN hφ (hgeo d hP hThrough hj) hk hD hp ?_
    have hd : gradientSize N θ ≤ N := by
      unfold gradientSize Tangent.FreeSum.localCap
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hN] : (1:ℝ) ≤ N)
        (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one N)
    exact (mul_le_of_le_one_left (pow_nonneg hD 3) hone).trans (pow_le_pow_left₀ hD hd 3)
  intro j hj
  have hp := hpre d hP hThrough hj.le
  refine hw d hgain hP hThrough hj hp (Eventually.of_forall fun t => ?_)
  exact d.observed_twins hj hp (hrates rₛ.property d hga hP hj.le hp)
    (hsingle d hP hThrough hj.le hk hk₁) (hrule rₛ.property d hga hP hj.le) (hcol rₛ.property d hP hj t) (hread rₛ.property d hP hj t)

end Board
end Gauge
end Critical.Shield.Method.Vary

end