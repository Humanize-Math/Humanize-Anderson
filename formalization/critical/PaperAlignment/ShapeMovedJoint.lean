import Critical.SpatialRestartFourthChain
import PaperAlignment.ShapeDriftScarce
import Critical.SpatialTotalPanels

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance shapeMovedJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance shapeMovedJointProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ : ℝ} {ζ₀ : Depth}


def SegmentSoftJoint (ζ₀ : Depth)
    (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∀ {C ε η : ℝ}, 0 ≤ C → 0 < ε → 0 < η →
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (R : UnitTorusOperator),
          IsDomainInverse (Local.op (matrixHeat G hG) ((a.pre j).A z) (Real.exp t ^ 2)) R →
          ∀ f : UnitTorusL2, ‖R f‖ ≤ Real.exp t^2*C → ‖f‖ ≤ C →
            (∀ᵐ x ∂ν, ‖f x‖ ≤ C/Real.exp t^2) →
            Fourth.Cost (R f) (Real.exp (M^ε) * (Real.exp t^2)^2) ∧
            Fourth.Charge (R f) a.τ (Real.exp t^2) M (Real.exp (η*M)) (Real.exp t^2)

theorem SegmentScarceAt.fourth_joint (h : SegmentScarceAt ζ₀ W₀ φ ψ m L B J K) (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ∀ {u} (top : Top (a.pre j) z u (Real.exp t) ξ A)
          {L : ℝ}, ‖u‖ ≤ D*L → Real.exp t^2*‖(a.pre j).A z ⟨u,top.dom⟩‖ ≤ D*L →
          Fourth.Charge u a.τ (Real.exp t^2) M (Real.exp (ε*M)) L := by
  obtain ⟨γ,hγ,hh⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  have hθ := (show 0 < ε/13 by positivity)
  obtain ⟨p⟩ := Flexible.threshold o q ξ hθ
  obtain ⟨H,hs⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ ho p.positive p.unit p.large
  filter_upwards [hs,deep_joint (ζ₀:=ζ₀) (W₀:=W₀) o q H hξ hA hθ D p,face_large q.beta]
    with M hrare hm ht
  intro tₛ htₛ a j t hM ha hf hp hn
  subst M
  obtain ⟨G,hG,h⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hp',he⟩ := hm h rfl (record_micro ha) (hrare htₛ rfl ha hf hp hn)
  rw [show 13*(ε/13) = ε by ring] at he
  exact ⟨E,hE,hp',fun z hz => he z hz (bare_of_origin ha.origin z)⟩

theorem SegmentScarceAt.joint_resolved (h : SegmentScarceAt ζ₀ W₀ φ ψ m L B J K) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
    ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (R : UnitTorusOperator),
          IsDomainInverse (Local.op (matrixHeat G hG) ((a.pre j).A z) (Real.exp t ^ 2)) R →
          ∀ f : UnitTorusL2, ‖R f‖ ≤ Real.exp t^2*C → ‖f‖ ≤ C →
            (∀ᵐ x ∂ν, ‖f x‖ ≤ C/Real.exp t^2) →
            Fourth.Charge (R f) a.τ (Real.exp t^2) M (Real.exp (ε*M)) (Real.exp t^2) := by
  obtain ⟨ξ,A,hξ,hA,ht⟩ := screened_top (Z:=Space Ω) hC
  filter_upwards [h.fourth_joint hξ.le hA hε (2*C),face_large q.beta] with M hm hs
  intro tₛ htₛ a j t hM ha hf hp hn
  subst M
  obtain ⟨_,_,ch⟩ := record_channel ha hf hs
  have hw := ch.small.shrink ch.pos (by linarith only [ch.pos])
  obtain ⟨E,hE,hp',he⟩ := hm htₛ rfl ha hf hp hn
  refine ⟨E,hE,hp',?_⟩
  intro z hz G hG R hr f hu hf hsize
  have eq := hr.apply_inverse f
  rw [Local.op_apply] at eq
  have top := ht hw hG (hr.inDomain f) eq (fun x => (W_ceiling hw hξ.le x _).trans hu) hsize
  have hd := screened_size _ hw.pos eq hu (mul_le_mul_of_nonneg_left hf (sq_nonneg _))
  exact he z hz top (hu.trans (by nlinarith only [mul_nonneg (sq_nonneg (Real.exp t)) hC]))
    (hd.trans_eq (by ring))


end Critical.Shield.Spatial.Deep

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedJointPanelsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def SegmentJointChain (ζ₀ : Spatial.Deep.Depth)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ J cap : ℝ, Spatial.Deep.SegmentSoftJoint ζ₀ W φ ψ m 2 B J cap

theorem segment_total_record (hc : Spatial.Deep.SegmentScarceAt ζ₀ W φ ψ m L B J Y)
    (hε : 0 < ε) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ M : ℝ in atTop, ∀ {A : ℝ} {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
      ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {F : ℝ}, 0 ≤ F → 1 ≤ (⌊A⌋₊:ℝ) → (⌊A⌋₊:ℝ) ≤ M →
      h.ProbePanel hj U F → h.PrefixAt j L J Y M →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-8*(ζ₀.val*M)) ∧
        ∀ z ∉ E, h.Panel hj z M (Real.exp (ε*M)) F := by
  filter_upwards [hc.joint_resolved hU hε] with M hm
  intro A tₛ htₛ s w h j hj F hF h₁ hn hp he
  obtain ⟨a,t,hM,he,hτ,ht,ha,hf,hs,hn'⟩ := he
  obtain ⟨E,hE,hu,hv⟩ := hm htₛ hM ha hf hs hn'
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

theorem segment_total_prefix (hc : Spatial.Deep.SegmentScarceAt ζ₀ W φ ψ m L B J Y)
    (hε : 0 < ε) {U : ℝ} (hU : 0 ≤ U) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1),
      ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k ≤ s.grid.k), ∀ {F M : ℝ}, 0 ≤ F → A ≤ M →
      (∀ j, ∀ hj : j < s.grid.k, h.ProbePanel hj U F) →
      (∀ j < k, h.PrefixAt j L J Y M) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(6*ζ₀.val)*A) ∧
        ∀ z ∉ E, ∀ j, ∀ hj : j < k, h.Panel (hj.trans_le hk) z M (Real.exp (ε*M)) F := by
  obtain ⟨M₀,hm⟩ := eventually_atTop.1 (segment_total_record hc hε hU)
  filter_upwards [eventually_ge_atTop M₀,eventually_ge_atTop (q.setup.loss.K+1)]
    with A ha ha' tₛ htₛ s w h k hk F M hF hM hp hu
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hb (j : Fin k) := hm M (ha.trans hM) htₛ h (j.isLt.trans_le hk) hF hn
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
end
