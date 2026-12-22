import Critical.AnnulusInputVector
import Critical.TangentStartTape

/-! Weighted deterministic bound for the preimage of the constant mode. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Shot
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)


local notation "ν" => (volume : Measure UnitTorus)

open Decay Spatial

theorem input_estimate (Z : Type) [MeasurableSpace Z] {δ B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (a : Contact Z δ) (z : Z),
      a.a = matrixHeat G hG → a.S = w^2 → Prepared (a.b.V z) w B →
      ∀ᵐ u ∂ν, ‖input a z u‖ ≤ C := by
  obtain ⟨D,γ,hD,hγ,hc⟩ := Spatial.Warm.boost_scalar
  obtain ⟨κ,hκ,hk,_,hg⟩ := Contact.weighted_fixed_green (Ω := Z) hd hB hγ
  obtain ⟨E,hE,he⟩ := W_window hκ
  let L := D * Real.exp κ * (4/δ) * E
  refine ⟨1+(L+L),by unfold L; positivity,?_⟩
  intro w hw hu hp G hG a z ha hS hv
  let f := a.fixedG z e₀
  have hh (x : UnitTorus) : Spatial.W x w κ f ≤ (4/δ*w^2)*(E*w^2) := by
    refine (hg hw hu hp hG a z ha hS hv x _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (he hw hu (show 0*w ≤ κ/3 by linarith) zero_le_one x (e₀) ?_).trans_eq (mul_one _)
    filter_upwards [unit_ae] with u hu
    change (e₀) u = 1 at hu
    simp [Spatial.window,hu]
  have hb (b : RealAxis.HeatSymbol) (hb : ∃ G, ∃ hG : matrixCube G (1/8), b = matrixHeat G hG) :
      ∀ᵐ x ∂ν, ‖boost b a.positive f x‖ ≤ L := by
    obtain ⟨G,hG,rfl⟩ := hb
    have hq : boost (matrixHeat G hG) a.positive =
        boost (matrixHeat G hG) (sq_pos_of_pos hw) := by congr 1
    rw [hq]
    filter_upwards [hc hw hu hp hκ hk hG f] with x hx
    refine hx.trans ((mul_le_mul_of_nonneg_left (hh x) (by positivity)).trans_eq ?_)
    unfold L
    field_simp
    ring
  have h₁ := hb a.a ⟨G,hG,ha⟩
  have h₂ := hb Screen.iso ⟨1,identityCube,iso_eq⟩
  rw [input,ContinuousLinearMap.sub_apply]
  filter_upwards [h₁,h₂,unit_ae,Lp.coeFn_add (e₀) (boost a.a a.positive f - boost Screen.iso a.positive f),
    Lp.coeFn_sub (boost a.a a.positive f) (boost Screen.iso a.positive f)] with u h₁ h₂ hu h₃ h₄
  change (e₀) u = 1 at hu
  rw [h₃,Pi.add_apply,hu,h₄,Pi.sub_apply]
  exact (norm_add_le _ _).trans (add_le_add (le_of_eq norm_one)
    ((norm_sub_le _ _).trans (add_le_add h₁ h₂)))

theorem input_uniform (Ω : Type) [MeasurableSpace Ω] (β : ℝ) (hb : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
      {B A : ℝ} {w : Input} {s : Gauge W φ m B A} {y : ℝ} (p : s.Shot y) (h : s.Room w),
      y ≤ -3 → ∀ z, ∀ᵐ u ∂ν, ‖input (h.contact p.bound p.arc) z u‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := input_estimate (ℕ → Ω) hb
    (by unfold Method.heatCost; positivity : 0 ≤ Method.heatCost)
  refine ⟨C,hC,?_⟩
  intro P W φ q m B A w s y p h hy z
  let t := Real.exp y
  have ht := Real.exp_pos y
  have ht₁ := Real.exp_le_one_iff.mpr (hy.trans (by norm_num))
  have hp : 2*Real.pi*t ≤ 1 := by
    suffices h : 2*Real.pi ≤ Real.exp (-y) by
      rwa [Real.exp_neg,← one_div,le_div_iff₀ ht] at h
    have h₁ : 2 ≤ Real.exp (-y/3) := by linarith only [hy,Real.add_one_le_exp (-y/3)]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₁ 3
    rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*(-y/3) = -y by norm_num;ring] at h₂
    linarith only [Real.pi_le_four,h₂]
  have hs : (h.contact p.bound p.arc).S = t^2 := by
    change Real.exp (- -y)^2 = _
    rw [neg_neg]
  exact hc ht ht₁ hp h.cube _ z rfl hs (h.prior_prepared p.bound p.arc ht hs z)

end Shot
end Gauge
end Critical.Shield.Method.Vary
