import Critical.SpatialFourthObserved
import Critical.SpatialTotalFourth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalPanelsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {L Y a₀ θ ε : ℝ}


variable {ζ₀ : Spatial.Deep.Depth}
theorem total_record (hc : Spatial.Deep.ScarceAt ζ₀ W φ m L B J Y)
    (hε : 0 < ε) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {F : ℝ}, 0 ≤ F → 1 ≤ (⌊A⌋₊:ℝ) → (⌊A⌋₊:ℝ) ≤ M →
      h.ProbePanel hj U F → h.PrefixAt j L J Y M →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, h.Panel hj z M (Real.exp (ε*M)) F := by
  filter_upwards [hc.joint_resolved hU hε] with M hm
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

theorem total_prefix (hc : Spatial.Deep.ScarceAt ζ₀ W φ m L B J Y)
    (hε : 0 < ε) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k ≤ s.grid.k), ∀ {F M : ℝ}, 0 ≤ F → A ≤ M →
      (∀ j, ∀ hj : j < s.grid.k, h.ProbePanel hj U F) →
      (∀ j < k, h.PrefixAt j L J Y M) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(6*ζ₀.val)*A) ∧
        ∀ z ∉ E, ∀ j, ∀ hj : j < k, h.Panel (hj.trans_le hk) z M (Real.exp (ε*M)) F := by
  obtain ⟨M₀,hm⟩ := eventually_atTop.1 (total_record hc hε hU)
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

theorem total_panels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b) (K : ℝ) (hθ : 0 ≤ θ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth} {J ε : ℝ} {rates : Contact.Rates}, 0 < ε →
        Spatial.Deep.ScarceAt ζ₀ W φ m 2 B J (rates.height φ β J) →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
          (v : Gauge W φ m B (-w.1)) {k : ℕ} (hk : k ≤ s.grid.k), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) →
          (∀ j < k, ObservedRecord W φ q m 2 B J rates (v.lockedSample w.2.1) j) →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(6*ζ₀.val)*A) ∧
            ∀ z ∉ E, ∀ j, ∀ hj : j < k,
              h.Panel (hj.trans_le hk) z (-w.1) (Real.exp (ε*(-w.1))) (Real.exp (-θ*A)) := by
  obtain ⟨L,hL⟩ := probe_panels W φ q B hb K hθ
  refine ⟨L,?_⟩
  intro m hm hp hf ζ₀ J ε rates hε hc
  obtain ⟨U,hU,hu⟩ := hL hm hp hf
  filter_upwards [hu,total_prefix hc hε hU] with A ha ha' s w h v k hk hl he ht hr
  refine ha' h hk (Real.exp_pos _).le hl (fun _ hj => ha h hj) ?_
  intro j hj
  exact h.prefix_of_observed v hl he (hj.trans_le hk)
    ((s.grid.logPoint_mono hj).trans_lt ht) (hr j hj)


end Room
end Gauge
end Critical.Shield.Method.Vary

