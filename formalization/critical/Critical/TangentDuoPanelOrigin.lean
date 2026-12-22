import Critical.TangentDuoPanelSurvey
import Critical.TangentDuoPanelHigh
import Critical.TangentDuoPanelPaid
import Critical.TangentDuoPanelCorner
import Critical.TangentDuoPanelIdle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelFreshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelFreshSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelFreshBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.safe h ((level) (i+1)))

theorem PanelSurvey.fresh (hs : PanelSurvey h o n u₀ χ c E)
    (hl : l ∈ b.faces i) (ht : s.grid.t (l+1) ≤ A^o*s.grid.t 0)
    {F : (ℕ → Ω) → ℝ} (hb : Bound ν₀ 256 F D)
    (hf : ∀ᵐ z ∂(μ₀), ∀ x, ‖h.frozenVectorRate l z v (b.earlierJet (i+1) X v a l z) x‖ ≤ F z)
    (he : 7^4*(D*Real.exp (-(A/12800))) ≤ (A^32)⁻¹*H) :
    Guard (μ₀) (fun x => h.frozen_touch l x \ E)
      (fun z x => ‖h.frozenVectorRate l z v (b.earlierJet (i+1) X v a l z) x‖) ((A^32)⁻¹*H) := by
  have hℓ := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (i+1)).bound
  let G := fun z => ‖hb.measured.mk F z‖
  have hm : Measurable G := hb.measured.stronglyMeasurable_mk.measurable.norm
  have hn := hb.measured.ae_eq_mk
  have hg : Bound ν₀ 256 G D := hb.major hm.aestronglyMeasurable
    (hn.mono fun z hz => by unfold G; rw [hz,norm_norm])
  have ht' : Guard (μ₀) (h.frozen_touch l) (fun z _ => G z) ((A^32)⁻¹*H) := by
    refine Guard.paid (h.frozen_touch_measurable l) (hm.comp measurable_fst)
      (fun z _ => norm_nonneg _) (fun z => ⟨G z,fun _ => le_rfl⟩) ?_
    intro x
    have hu := mul_nonneg hb.pos (Real.exp_pos (-(A/12800))).le
    refine Bound.mono_measure (Bound.mono
      (h.frozen_touch_sum l (by decide : (128:ℕ) ≠ 0) hℓ x hm hu ?_) he)
      Measure.restrict_le_self
    intro j
    apply Bound.indicator _ (h.frozenCell_meas l j)
    apply hg.short
    rw [show -256*(A/12800) = -(1/50)*A by ring]
    exact hs.active l hℓ ht j
  obtain ⟨Y,hY,hy,h₁,h₂,h₃⟩ := ht'
  refine ⟨Y,hY,hy,h₁,h₂,?_⟩
  filter_upwards [hf,h₃,ae_mono (show (μ₀) ≤ ν₀ from Measure.restrict_le_self) hn]
    with z hz ht he
  intro x hx
  exact (hz x).trans ((he.le.trans (le_abs_self _)).trans (ht x hx.1))

theorem fresh_observation (hs : PanelSurvey h o n u₀ χ c E) (hd : CommonDecision h)
    (hl : l ∈ b.faces i) (ht : s.grid.t (l+1) ≤ A^o*s.grid.t 0)
    (hp : RateProbes s K) (hg : ‖w.2.1.2.1‖ ≤ 1) (hh : 0 ≤ H)
    (hK : sensorCost q K ≤ A) {r : ℕ} (hr : (1+allGain m K)^l ≤ A^(o*r))
    (hf : shortSize s v ≤ A^9*H)
    (hw : Bound ν₀ 256 h.width (A^5/s.startTime))
    (hu : Capped (μ₀) 256 (fun z => a • (b.terminalMotion (i+1) X).response l z)
      (Real.exp (A/25600)*H/s.startTime))
    (he : 7^4*(A^(o+o*r+9+7)*(Real.exp (A/25600)*H)*Real.exp (-(A/12800))) ≤ (A^32)⁻¹*H) :
    Guard (μ₀) (fun x => h.frozen_touch l x \ E)
      (fun z x => ‖h.frozenVectorRate l z v (b.earlierJet (i+1) X v a l z) x‖) ((A^32)⁻¹*H) := by
  let V := (1+allGain m K)^l*shortSize s v
  let T := sensorCost q K*s.grid.t (l+1)
  have hc : 0 ≤ (1:ℝ) := zero_le_one
  have hV := allGain_nn m K
  have hn := shortSize_nn s v
  have ht₁ := s.grid.pos (l+1)
  have ht₂ : 0 ≤ T := mul_nonneg (sensorCost_nn _ _) ht₁.le
  have hv₁ : 0 ≤ V := by unfold V; positivity
  obtain ⟨Y,hY,hy⟩ := hu
  have hm := h.safe_meas (s.flat_shot b.grid (i+1)).bound
  have hZ := (hw.scale V).add (hY.indicator hm) (by decide)
  rw [Real.norm_of_nonneg hv₁] at hZ
  have hF := hZ.scale T
  rw [Real.norm_of_nonneg ht₂] at hF
  have hb : (s.grid.t (l+1)) ≤ A^o*s.startTime := by rw [s.grid.start] at ht;exact ht
  have hx := short_budget (by linarith only [s.large] : 2 ≤ A) hh ht₁ s.startTime_pos
    (by positivity) hn hY.pos hb hK hr hf le_rfl
  refine PanelSurvey.fresh b hs hl ht (hF.mono hx) ?_ he
  have hℓ := (Finset.mem_Ico.mp hl).2
  have hj := hℓ.trans_le (s.flat_shot b.grid (i+1)).bound
  have hjet := ae_mono (Measure.restrict_mono (Shot.later_safe h hℓ.le) le_rfl)
    (h.tangentJet_eq b.room hj.le v)
  filter_upwards [hy,ae_restrict_mem hm,hjet] with z hz hz' hw
  intro x
  let U := a • (b.terminalMotion (i+1) X).response l z
  have hprice := h.frozen_short_bound hj hp hg z v (-U) hc x
  rw [one_mul,one_mul,one_smul,norm_neg] at hprice
  have heq : b.earlierJet (i+1) X v a l z = h.frozenJet v s.surface l z + -U := by
    have haa (T : Op) : (a:ℂ) • T = a • T := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    rw [earlierJet,Room.correctedJet,hw,hd.jet v l hj.le,haa,sub_eq_add_neg]
  rw [heq,indicator_of_mem hz']
  exact hprice.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) ht₂)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

