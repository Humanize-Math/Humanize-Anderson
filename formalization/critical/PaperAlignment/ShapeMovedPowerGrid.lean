import PaperAlignment.ShapeDriftLocked
import PaperAlignment.ShapeRadialInward
import PaperAlignment.ShapeMovedPowerSixteen
import PaperAlignment.ShapeMovedEnergy
import Critical.AnnulusPowerBoard
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedPowerGrid_powerSensorProbeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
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

open Spatial.Quartic

theorem segment_record16 (hc : Spatial.Deep.SegmentSixteen ζ₀ W φ ψ m L B J Y)
    (hε : 0 < ε) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {A : ℝ} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {F : ℝ},
      h.ProbePanel hj U F → h.PrefixAt j L J Y M →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, h.Observed16 hj z (M^ε) := by
  filter_upwards [hc (show 0 < U+1 by positivity) hε] with M hm
  intro tₛ htₛ A s w h j hj F hp he
  obtain ⟨a,t,hM,he,_,ht,ha,hf,hs,hn'⟩ := he
  obtain ⟨E,hE,hu,hv⟩ := hm htₛ hM ha hf hs hn'
  obtain ⟨E',hE',hu',hv'⟩ := h.layer_fibres j hE
  refine ⟨E',hE',hu'.trans hu,?_⟩
  intro z hz
  obtain ⟨u,hu,hu'⟩ := hv' z hz
  have hh := hv u hu (Frozen.cube (mul_pos (by norm_num : (0:ℝ)<10) q.setup.pos)
    q.setup.small) (h.selected hj z)
  rw [ht,he,hu'] at hh
  rw [← Real.sq_sqrt (s.grid.pos (j+1)).le] at hh
  have hre : Real.exp t = Real.sqrt (s.grid.t (j+1)) := by rw [← ht,Real.sqrt_sq (Real.exp_pos _).le]
  rw [hre,Real.sq_sqrt (s.grid.pos (j+1)).le] at hh
  have hh' := hh (Frozen.Reference.inverse h hj z h.frozen_above)
  intro x l
  obtain ⟨hw,_,hw',_⟩ := hp z x l
  exact hh' _ (hw'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (s.grid.pos _).le)) (hw.trans (le_add_of_nonneg_right zero_le_one))

theorem segment_prefix16 (hc : Spatial.Deep.SegmentSixteen ζ₀ W φ ψ m L B J Y)
    (hε : 0 < ε) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k ≤ s.grid.k), ∀ {F M : ℝ}, A ≤ M →
      (∀ j, ∀ hj : j < s.grid.k, h.ProbePanel hj U F) →
      (∀ j < k, h.PrefixAt j L J Y M) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(6*ζ₀.val)*A) ∧
        ∀ z ∉ E, ∀ j, ∀ hj : j < k, h.Observed16 (hj.trans_le hk) z (M^ε) := by
  obtain ⟨M₀,hm⟩ := eventually_atTop.1 (segment_record16 hc hε hU)
  filter_upwards [eventually_ge_atTop M₀,eventually_ge_atTop (q.setup.loss.K+1)]
    with A ha ha' tₛ htₛ s w h k hk F M hM hp hu
  have hb (j : Fin k) := hm M (ha.trans hM) htₛ h (j.isLt.trans_le hk) (hp _ _) (hu j j.isLt)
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

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedPowerGrid_powerSixteenArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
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

theorem segment_measured_arc16 (hc : Spatial.Deep.SegmentSixteen ζ₀ W φ ψ m 2 B J T)
    (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {A : ℝ} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      (v : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B (-w.1)) {j : ℕ} {R t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
      -w.1 = M → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ → t < -β*(-w.1) →
      AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m 2 B J (v.sample w.2.1) →
      Inward (v.sample w.2.1) P R T → Through (s.rolling (-w.1) w.2.1) P t R →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, PowerArc16 (h.contact hj ht) z (M^η) C := by
  let D := max C (C/β)
  have hc' : 0 < D := hC.trans_le (le_max_left _ _)
  filter_upwards [hc hc' hη] with M hm tₛ htₛ A s w h v j R t hj ht hM hl he hy ha hi hp
  obtain ⟨hf,hu,_⟩ := h.matched_physical v hl he hj ht hy
  have hs := ((s.through v w.2.1 hl he hy).mp hp).near
    (by linarith only [hi.large]) hi.gap hf
  have hm' : (v.sample w.2.1).i.length = M := (record_length v.pos w.2.1).trans hM
  obtain ⟨E,hE,hp',hv⟩ := hm htₛ hm' ha hf (hi.reliable.2 j hf.bound hs.1) hs
  obtain ⟨E',hE',hu',hv'⟩ := h.true_fibres j hE
  refine ⟨E',hE',hu'.trans hp',?_⟩
  intro z hz f h₀
  obtain ⟨u,hu₀,he'⟩ := hv' z hz
  let y := h.contact hj ht
  have hi' := hv u hu₀ h.cube (y.G z)
  rw [hu,he',← h.true_arc_time hj ht] at hi'
  have hg : ‖y.G z f‖ ≤ y.S*D :=
    ((y.G z).le_opNorm f).trans ((mul_le_mul_of_nonneg_right (y.solve z).choose_spec.2 (norm_nonneg f)).trans
      ((mul_le_mul_of_nonneg_left h₀ (div_pos y.positive q.beta).le).trans (by
        rw [div_mul_eq_mul_div,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) y.positive.le)))
  rw [show (h.contact hj ht).S^2 = Real.exp t^4 by rw [h.true_arc_time hj ht];ring]
  refine hi' ?_ f hg (h₀.trans (le_max_left _ _))
  · rw [h.true_arc_time hj ht]
    exact h.true_inverse hj ht z

open Shot.Backheat Alarm.OffBall.Source
set_option maxHeartbeats 1300000
theorem segment_gather16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    (hc : SegmentClipping W φ ψ (64*(Spatial.Deep.bump ζ₀).val) B)
    (K : ℝ) (hw : shapeProbeWidth W q B m.H K ≤ m.C)
    (hloc : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ {η C : ℝ}, 0 < η → 0 < C →
      ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
      ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
        {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
        -w.1 = A → Trajectory.Body.Safe β J A w.2.1 → t ≤ -A/100 →
        Through (s.rolling A w.2.1) P (-A/100) (2*R) →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, h.Gather16 hj ht z (A^η) C := by
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((segment_tailed16 W φ ψ m 2 (by norm_num) hf hb hT).and
    (segment_all_inward W φ ψ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  obtain ⟨D,hD,hprobe⟩ := shape_given_probes W q B zero_lt_one K
    (le_max_left 0 (historyExponent m+22)) hw hloc hf
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hin] with R hr
  intro J η C hη hC
  obtain ⟨e,he,hz⟩ := hpeel J (6*(2*R))
  have hα : 0 ≤ 64*(Spatial.Deep.bump ζ₀).val := by
    have := Spatial.Deep.depth_pos (Spatial.Deep.bump ζ₀)
    positivity
  obtain ⟨κ,hκ,hp⟩ := he.stopped_tests (by norm_num) hb hf hα hc hT hh hK hk' hm'
  have hs := Spatial.Deep.segment_scarcity he (by norm_num) hb hf hc hT hh hK hk' hm'
  have h16 : Spatial.Deep.SegmentSixteen ζ₀ W φ ψ m 2 B J (6*(2*R)) :=
    Spatial.Deep.segment_solved16 hs (Spatial.Quartic.segment_moderate_flags he
      hf.profiles hf.moving (by norm_num) hb hz)
  filter_upwards [hr J (6*(2*R)) le_rfl,hp,hprobe,segment_prefix16 h16 hη hD,
    segment_measured_arc16 h16 hη hC] with A hi hp hu' hpan harc tₛ htₛ s w h j t hj ht hw hx hy hv
  subst A
  have ha := s.valid hx
  have he' := s.at_length w.2.1
  have ht' : t < -β*(-w.1) := by
    linarith only [hy,s.pos,mul_le_mul_of_nonneg_right hu s.pos.le]
  have hi' := hi htₛ _ he' ha
  obtain ⟨F,hF,hq',hf'⟩ := harc htₛ h s hj ht rfl le_rfl rfl ht' ha hi'
    (fun i h y h' ht' => hv i h y h' (ht'.trans hy))
  obtain ⟨hkh,hfh,_⟩ := h.lockedTests_of_same (κ:=κ) (H:=64*(Spatial.Deep.bump ζ₀).val) rfl hj (ht.1.trans_lt ht')
  rw [s.rolling_at_base] at hv
  obtain ⟨_,h₂⟩ := hp htₛ he' ha hi' hv hkh (hfh.trans_le (ht.1.trans hy))
  obtain ⟨E,hE,hp',he'⟩ := hpan htₛ h hj le_rfl (fun _ hj => hu' h hj)
    (h.capped_at_same rfl hj (ht.1.trans_lt ht') h₂)
  rw [show -8*(ζ₀.val*(-w.1)) = -(8*ζ₀.val)*(-w.1) by ring] at hq'
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans ?_,?_⟩
  · have hb : 1+1 ≤ Real.exp (ζ₀.val*(-w.1)) := by
      linarith only [s.large,Real.add_one_le_exp (ζ₀.val*(-w.1)),mul_le_mul_of_nonneg_right ζ₀.property s.pos.le]
    have hx : Real.exp (-(8*ζ₀.val)*(-w.1)) ≤ Real.exp (-(6*ζ₀.val)*(-w.1)) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_nonneg (Spatial.Deep.depth_pos ζ₀).le s.pos.le]
    refine (add_le_add hp' (hq'.trans hx)).trans ?_
    rw [← two_mul,show (2:ℝ)=1+1 by norm_num]
    exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  intro z hz
  exact ⟨he' z (fun he => hz (.inl he)),hf' z (fun hf => hz (.inr hf))⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

end
