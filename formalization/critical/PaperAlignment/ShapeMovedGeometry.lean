import PaperAlignment.ShapeMovedPrices
import PaperAlignment.ShapeMovedEnergy
import PaperAlignment.ShapeJumpSafety
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedGeometry_annularGradientMatchedPostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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

open Alarm.Selection Alarm.OffBall.Source
theorem shape_gradient_geometry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hclip : SegmentClipping W φ ψ (restartPrice m K + 2) (B/2))
    (hsc : SegmentScreens W φ ψ m 2 B (restartPrice m K + 13))
    (hc : SegmentClipping W φ ψ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ A in atTop,
    ∀ {θ M : ℝ}, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned r₀) (-A,x,0) A θ M),
      (-A,x,0) ∈ Plate β J A → Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
        ∀ {j}, j ≤ Tangent.Radii.count A A θ → d.gradientGeometry j C := by
  let ζ₀ := plateDepth (frozenExponent q m.H K)
  have hα : 0 ≤ 64*ζ₀.val := by have := Spatial.Deep.depth_pos ζ₀; positivity
  have hs := shape_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hclip hsc
  have hl := segment_locked_tests W φ ψ m hB family hc hα hT hh hδ hβ
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually hs,hl] with R hs hl
  intro J
  obtain ⟨κ,hκ,hℓ⟩ := hl (2*J)
  have hcost : 6*ζ₀.val+10 ≤ 64*ζ₀.val := by linarith only [ζ₀.property]
  obtain ⟨n,γ,C,hγ,_,hC,hLayout⟩ := segment_layout (J:=2*J) W φ ψ m family.profiles hB hκ
    (by have := Spatial.Deep.depth_pos ζ₀; positivity : (0:ℝ) ≤ 6*ζ₀.val) hcost zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [hs (2*J),hℓ,hLayout,cube_allowance hγ q.setup.loss.K,eventually_ge_atTop (2:ℝ)]
    with A hs hℓ hLayout hv ha θ M F rₛ x d hP hThrough j hj
  let s := F.pinned rₛ
  let g := d.room.self_of_nhds
  have hw : -(-A,x,(0:State)).1 = A := neg_neg A
  have hg : Trajectory.Body.Safe β (2*J) A x := by simpa only [neg_neg] using hP.2.2
  have he := s.scheduled d.fit d.small hj
  have hy := he.arc.1.trans (d.radius_upper hj)
  have hp := restartPrice_lower m K
  have h₁ := hs rₛ.property g hw hg hThrough he (d.radius_upper hj)
  refine ⟨h₁.trans (Real.exp_le_exp.mpr ?_),hC,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hp s.pos.le,s.pos]
  have h₂ := hℓ rₛ.property g hw hg hThrough he.bound hy
  obtain ⟨E,hE,hμ,hg'⟩ := hLayout rₛ.property g he.bound hw hg h₂
  refine ⟨Real.exp (γ*A),E,Real.one_le_exp_iff.mpr (mul_nonneg hγ.le s.pos.le),?_,hE,?_,
    fun z hz => (hg' z hz).2.2⟩
  · exact (Nat.cast_le.mpr he.bound).trans (s.grid.count.trans
      ((mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith only [ha] : 1 ≤ A)
        (by decide : (3:ℕ) ≠ 0)) q.setup.loss.pos.le).trans hv))
  have hf : 256*(frozenExponent q m.H K+12) ≤ ζ₀.val := le_max_right _ _
  have hq : 256*(historyExponent m+63)+1 ≤ 6*ζ₀.val := by
    rw [frozenExponent_eq] at hf
    linarith only [hf,mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  have hx : 4 ≤ 2*Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  refine hμ.trans ((mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_)
  rw [mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right hq s.pos.le])) (by norm_num)


theorem shape_gradient_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hclip : SegmentClipping W φ ψ (restartPrice m K + 2) (B/2))
    (hsc : SegmentScreens W φ ψ m 2 B (restartPrice m K + 13))
    (hc : SegmentClipping W φ ψ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ {κ θ : ℝ}, 0 < κ → 0 < θ → θ ≤ 1 →
    ∀ᶠ M in atTop, ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned r₀) (-A,x,0) A θ M), 0 ≤ x.2.1 → (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
      ∀ {j} (hj : j < Tangent.Radii.count A A θ)
        [NeZero (Tangent.Radii.order A A θ j)] (v : View (Tangent.Radii.order A A θ j) A θ) {t : UnitTorus},
          d.RawGradient hj v t κ (gradientSize A θ) (gradientSize A θ) →
            ∃ κ Y, d.Patterns hj v t x.2.1 κ Y := by
  filter_upwards [shape_gradient_geometry W φ ψ m hB family K hclip hsc hc hT hh hδ hβ]
    with R hr
  intro J
  have hJ := hr J
  intro κ θ hk ht hu
  obtain ⟨C,_,h⟩ := hJ
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (24/κ)] with M hM
  filter_upwards [gradient_budget q.setup (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) hk ht C M,eventually_ge_atTop A₀] with N hn hn'
  intro F rₛ x d hgain hP hThrough j hj
  intro _ v t hraw
  obtain ⟨hN,hlog,hφ,hD,hd,hp,hv,hc⟩ := hn
  have hm : 24 ≤ κ*M := by rw [mul_comm]; exact (div_le_iff₀ hk).mp hM
  have ha := (by norm_num : (1:ℝ) ≤ 100).trans hN
  exact ⟨κ,gradientSize N θ ^ 3,hraw.patterns hj hgain hP hN ha hφ hu hlog
    (h₀' N hn' d hP hThrough hj.le) hk hd hm hD hD
    (pow_nonneg hD _) hp hv hc⟩


theorem shape_patterns_of_pairs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hclip : SegmentClipping W φ ψ (restartPrice m K + 2) (B/2))
    (hsc : SegmentScreens W φ ψ m 2 B (restartPrice m K + 13))
    (hc : SegmentClipping W φ ψ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ (n : ℕ) {γ c C ξ κ θ : ℝ},
    0 < γ → 0 < c → 0 ≤ C → 22 ≤ ξ →
    0 < κ → 2*κ*m.C ≤ 1 → 0 < θ → θ ≤ 1 →
    ∀ᶠ M in atTop, ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned r₀) (-A,x,0) A θ M), 0 ≤ x.2.1 → (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
      ∀ {j} (hj : j < Tangent.Radii.count A A θ),
        d.TamePrefix j n K γ c C ξ →
        (∀ᵐ t ∂(volume : Measure UnitTorus), d.ObservedPairs hj n κ t) →
        d.PointPatterns hj x.2.1 := by
  filter_upwards [shape_gradient_uniform W φ ψ m hB family K hclip hsc hc hT hh hδ hβ] with R h
  intro J
  intro n γ c C ξ κ θ hγ hc' hC hξ hk hκ ht hu
  filter_upwards [h J (show 0 < κ/8 by positivity) ht hu,eventually_ge_atTop (6/κ)] with M h hM
  have hm : 6 ≤ κ*M := by rw [mul_comm];exact (div_le_iff₀ hk).mp hM
  filter_upwards [h,shape_sensor_charges W φ ψ m B K n hγ hc' hC hξ hk hκ m.size ht hu,
    shape_sensor_pairs W φ ψ m B K n hγ hc' hC hξ hk hκ m.size ht hu,
    shape_sensor_cross W φ ψ m B K n hγ hc' hC hξ hk hκ m.size ht hu,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 4)] with N h h₁ h₂ h₄ hn h₃
  intro F rₛ x d hg' hP hThrough j hj hpre hraw
  have hga : 1 ≤ x.2.1*N := by rw [mul_comm];exact d.origin_lower hP
  have hcharges := h₁ rₛ.property d hga hP hj.le hpre
  have hpairs := h₂ rₛ.property d hg' hP hj.le hpre
  obtain ⟨v,hv⟩ := d.panel_view hj h₃
  have ho : 0 < Tangent.Radii.order N N θ j :=
    (Nat.mul_pos (by decide : (0:ℕ)<4) (d.grids (k:=j+1) hj).annulus).trans_le
      ((d.grids (k:=j+1) hj).cells ⟨j,Nat.lt_succ_self j⟩)
  letI : NeZero (Tangent.Radii.order N N θ j) := ⟨ho.ne'⟩
  refine ⟨v,hv,?_⟩
  filter_upwards [hraw] with t hp
  exact h d hg' hP hThrough hj v (hp.gradient hj hcharges hpairs
    (h₄ rₛ.property d hg' hP hj.le hpre) hn hk hm ht v hv)


end Board
end Gauge
end Critical.Shield.Method.Vary
end