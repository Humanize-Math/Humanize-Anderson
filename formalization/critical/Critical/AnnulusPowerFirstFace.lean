import Critical.AnnulusPowerBase
import Critical.AnnulusFreeGradientHorizon

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance powerSixteenFirstFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Spatial.Quartic

open Board

theorem horizon16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hpow : Surface16 (plateDepth (frozenExponent q m.H K)) W φ m B) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    let ζ₀ := plateDepth (frozenExponent q m.H K)
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → s.grid.logPoint k < -β*A → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, h.Gather16 hk ht z (A^η) pulseCost16 := by
  intro ζ₀
  obtain ⟨l,hsc,hin⟩ := (hpow.and
    (all_inward W φ m 2 (by norm_num) family hh hB hδ hβ hT)).exists
  have hw := watch16 W φ q hB zero_lt_one K (le_max_left 0 (historyExponent m+22))
    hK hloc family hpow hc hT hh hδ hβ
  filter_upwards [hw,hin] with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  intro η hη
  filter_upwards [hj hη,hj',base_arc16 (hsc J) hη pulseCost16_pos]
    with A he ha hb s x h k hk t ht hy hlog hx hf
  have hc : Through (s.rolling A x) P (s.grid.logPoint k) R := by
    apply (s.through s x le_rfl rfl hlog).mpr
    exact fun i hi t ht₀ ht₁ => hf i hi t ht₀ (ht₁.trans hlog.le)
  have he₀ := he h
  simp only [neg_neg] at he₀
  obtain ⟨E,hE,hp',he'⟩ := he₀ s hk le_rfl trivial hlog hx (hs h hk).1 hc
  have hv := s.valid hx
  obtain ⟨F,hF,hq',hf'⟩ := hb h hk ht hy hv (ha _ (s.at_length x) hv) hf
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans ?_,?_⟩
  · have hb : 1+1 ≤ Real.exp (ζ₀.val*A) := by
      linarith only [s.large,Real.add_one_le_exp (ζ₀.val*A),mul_le_mul_of_nonneg_right ζ₀.property s.pos.le]
    have hx : Real.exp (-8*(ζ₀.val*A)) ≤ Real.exp (-(6*ζ₀.val)*A) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_nonneg (Spatial.Deep.depth_pos ζ₀).le s.pos.le]
    refine (add_le_add hp' (hq'.trans hx)).trans ?_
    rw [← two_mul,show (2:ℝ)=1+1 by norm_num]
    change (1+1)*Real.exp (-(6*ζ₀.val)*A) ≤ Real.exp (-(5*ζ₀.val)*A)
    exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  intro z hz
  exact ⟨he' z (fun he => hz (.inl he)),hf' z (fun hf => hz (.inr hf))⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
