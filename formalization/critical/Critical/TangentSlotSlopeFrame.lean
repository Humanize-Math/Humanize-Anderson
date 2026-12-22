import Critical.SpatialTotalPhysical
import Critical.SpatialTotalPanels
import Critical.SpatialRestartFourthObjective

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSlopeFrameFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- Fourth moment estimate on the family of rate thresholds used in inward continuation. -/
def SoftChain (ζ₀ : Spatial.Deep.Depth)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ l in atTop, ∀ J : ℝ, Spatial.Deep.SoftFourth ζ₀ W φ m 2 B J ((rateAt l).height φ β J)

theorem power_compare {ε M : ℝ} (ha : 2 ≤ A) (hm : 0 ≤ M) (hu : M ≤ 2*A) (he : 0 < ε) :
    Real.exp (M^(ε/2)) ≤ Real.exp (A^ε) := by
  have hp : 0 < A := by linarith only [ha]
  refine Real.exp_le_exp.mpr ((Real.rpow_le_rpow hm (hu.trans
    (by nlinarith only [ha] : 2*A ≤ A^2)) (half_pos he).le).trans_eq ?_)
  rw [← Real.rpow_natCast_mul hp.le]
  congr 1
  push_cast
  ring

theorem soft_arc (hc : Spatial.Deep.SoftFourth ζ₀ W φ m 2 B J T)
    (hη : 0 < η) (hC : 0 ≤ C) :
    ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      (v : Gauge W φ m B (-w.1)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
      AdmissibleRecord W φ q m 2 B J (v.sample w.2.1) →
      Inward (v.sample w.2.1) P R T → Through (s.rolling (-w.1) w.2.1) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, HeatCharge (h.contact hj ht) z s.startTime M (Real.exp (M^η)) C := by
  let D := max C (C/β)
  have hc' : 0 ≤ D := hC.trans (le_max_left _ _)
  filter_upwards [hc hc' hη] with M hm A s w h v j R t hj ht hM hl he hy ha hi hp
  obtain ⟨hf,hu,hτ⟩ := h.matched_physical v hl he hj ht hy
  have hs := ((s.through v w.2.1 hl he hy).mp hp).near
    (by linarith only [hi.large]) hi.gap hf
  have hm' : (v.sample w.2.1).i.length = M := (record_length v.pos w.2.1).trans hM
  obtain ⟨E,hE,hp',hv⟩ := hm hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
  obtain ⟨E',hE',hu',hv'⟩ := h.true_fibres j hE
  refine ⟨E',hE',hu'.trans hp',?_⟩
  intro z hz f h₀ h₁
  obtain ⟨u,hu₀,he'⟩ := hv' z hz
  let y := h.contact hj ht
  have hi' := hv u hu₀ h.cube (y.G z)
  rw [hτ,hu,he',← h.true_arc_time hj ht] at hi'
  have hg : ‖y.G z f‖ ≤ y.S*D :=
    ((y.G z).le_opNorm f).trans ((mul_le_mul_of_nonneg_right (y.solve z).choose_spec.2 (norm_nonneg f)).trans
      ((mul_le_mul_of_nonneg_left h₀ (div_pos y.positive q.beta).le).trans (by
        rw [div_mul_eq_mul_div,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) y.positive.le)))
  refine hi' ?_ f hg (h₀.trans (le_max_left _ _)) ?_
  · rw [h.true_arc_time hj ht]
    exact h.true_inverse hj ht z
  filter_upwards [h₁] with x hx using hx.trans
    (div_le_div_of_nonneg_right (le_max_left _ _) y.positive.le)


variable {ε Y : ℝ}
theorem soft_record (hc : Spatial.Deep.SoftFourth ζ₀ W φ m L B J Y)
    (hε : 0 < ε) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {F : ℝ}, 0 ≤ F → 1 ≤ (⌊A⌋₊:ℝ) → (⌊A⌋₊:ℝ) ≤ M →
      h.ProbePanel hj U F → h.PrefixAt j L J Y M →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, h.Panel hj z M (Real.exp (M^ε)) F := by
  filter_upwards [hc hU hε] with M hm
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
  refine ⟨hn,h₁,hF,?_⟩
  intro x l
  obtain ⟨hw,hq,hw',e,r,he',hr,hr',hh'',hx,hb⟩ := hp z x l
  exact ⟨e,r,⟨he',hr,hr',hh'',hx,hh' _ hw' hw hq⟩,hb⟩

theorem soft_prefix (hc : Spatial.Deep.SoftFourth ζ₀ W φ m L B J Y)
    (hε : 0 < ε) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k ≤ s.grid.k), ∀ {F M : ℝ}, 0 ≤ F → A ≤ M →
      (∀ j, ∀ hj : j < s.grid.k, h.ProbePanel hj U F) →
      (∀ j < k, h.PrefixAt j L J Y M) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(6*ζ₀.val)*A) ∧
        ∀ z ∉ E, ∀ j, ∀ hj : j < k, h.Panel (hj.trans_le hk) z M (Real.exp (M^ε)) F := by
  obtain ⟨M₀,hm⟩ := eventually_atTop.1 (soft_record hc hε hU)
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
