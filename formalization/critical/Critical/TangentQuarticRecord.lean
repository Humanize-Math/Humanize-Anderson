import Critical.SpatialRestartFourthPulse
import Critical.TangentQuarticColumn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticDualRecordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {ε Y : ℝ}
theorem dual_record (hc : Spatial.Deep.SoftJoint ζ₀ W φ m L B J Y)
    (hε : 0 < ε) (hη : 0 < η) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {F : ℝ}, 0 ≤ F → 1 ≤ (⌊A⌋₊:ℝ) → (⌊A⌋₊:ℝ) ≤ M →
      h.ProbePanel hj U F → h.PrefixAt j L J Y M →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, h.DualPanel hj z M (Real.exp (M^ε)) (Real.exp (η*M)) F := by
  filter_upwards [hc hU hε hη] with M hm
  intro A s w h j hj F hF h₁ hn hp he
  obtain ⟨a,t,hM,he,hτ,ht,ha,hf,hs,hn'⟩ := he
  obtain ⟨E,hE,hu,hv⟩ := hm hM ha hf hs hn'
  obtain ⟨E',hE',hu',hv'⟩ := h.layer_fibres j hE
  refine ⟨E',hE',hu'.trans hu,?_⟩
  intro z hz
  obtain ⟨u,hu,hu'⟩ := hv' z hz
  have hh := hv u hu (Frozen.cube (mul_pos (by norm_num : (0:ℝ)<10) q.setup.pos)
    q.setup.small) (h.selected hj z)
  rw [hτ,ht,he,hu'] at hh
  have hh' := hh (Frozen.Reference.inverse h hj z h.frozen_above)
  have hM' : 0 ≤ M := by linarith only [hn,h₁]
  refine ⟨⟨hn,h₁,hF,?_⟩,?_,Real.one_le_exp_iff.mpr (by positivity)⟩
  · intro x l
    obtain ⟨hw,hq,hw',e,r,he',hr,hr',hh'',hx,hb⟩ := hp z x l
    exact ⟨e,r,⟨he',hr,hr',hh'',hx,(hh' _ hw' hw hq).2⟩,hb⟩
  · intro x l
    obtain ⟨hw,hq,hw',_⟩ := hp z x l
    exact (hh' _ hw' hw hq).1

theorem dual_prefix (hc : Spatial.Deep.SoftJoint ζ₀ W φ m L B J Y)
    (hε : 0 < ε) (hη : 0 < η) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k ≤ s.grid.k), ∀ {F M : ℝ}, 0 ≤ F → A ≤ M →
      (∀ j, ∀ hj : j < s.grid.k, h.ProbePanel hj U F) →
      (∀ j < k, h.PrefixAt j L J Y M) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(6*ζ₀.val)*A) ∧
        ∀ z ∉ E, ∀ j, ∀ hj : j < k, h.DualPanel (hj.trans_le hk) z M (Real.exp (M^ε)) (Real.exp (η*M)) F := by
  obtain ⟨M₀,hm⟩ := eventually_atTop.1 (dual_record hc hε hη hU)
  filter_upwards [eventually_ge_atTop M₀,eventually_ge_atTop (q.setup.loss.K+1)]
    with A ha ha' s w h k hk F M hF hM hp hu
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hb (j : Fin k) := hm M (ha.trans hM) h (j.isLt.trans_le hk) hF hn
    ((Nat.floor_le s.pos.le).trans hM) (hp _ _) (hu j j.isLt)
  choose E he hw hh using hb
  refine ⟨⋃ j, E j,MeasurableSet.iUnion he,?_,?_⟩
  · have h₁ : (k : ℝ) ≤ Real.exp (2*A) := by
      rw [two_mul,Real.exp_add]
      have hp := Real.add_one_le_exp A
      have hh := q.setup.loss.pos
      refine le_trans (b:=(s.grid.k:ℝ)) (by exact_mod_cast hk) (s.grid.count.trans ?_)
      exact mul_le_mul (by linarith only [ha',hp]) (by linarith only [hp]) s.pos.le (Real.exp_pos _).le
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun j _ => hw j)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ζ₀.property s.pos.le,
      mul_le_mul_of_nonneg_left hM (Spatial.Deep.depth_pos ζ₀).le]
  · intro z hz j hj
    exact hh ⟨j,hj⟩ z (fun he => hz (mem_iUnion.mpr ⟨⟨j,hj⟩,he⟩))

end Room
end Gauge
end Critical.Shield.Method.Vary
