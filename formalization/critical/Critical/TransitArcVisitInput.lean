import Critical.TransitArcVisitHeat
import Critical.AnnulusInput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance visitInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000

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
open TwoLoop.Physical TwoLoop.Return LinearFlow
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Shot
variable (p : s.Shot y) (h : s.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (s.grid.firstFace y)
open Lens Lens.Annular LinearFlow.Meter


variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)
local notation "ν" => (volume : Measure UnitTorus)

def visitInput (k : Grid 4) : UnitTorusL2 :=
  let e := torusOperatorMode 1 k
  let b := Real.exp (a.S/16*frequency k)
  (b:ℂ) • e + Pin.gain a (a.fixedG z e)

theorem visit_input_heat (k : Grid 4) :
    Pin.heat a (visitInput a z k) = Pin.enter a z (torusOperatorMode 1 k) := by
  let e := torusOperatorMode 1 k
  let b := Real.exp (a.S/16*frequency k)
  have hx : Pin.heat a ((b:ℂ) • e) = e := by
    unfold Pin.heat e b
    rw [map_smul,torusFourierHeat_apply_unit_mode,smul_smul,torusHeatSymbol,
      Complex.ofReal_exp,← Complex.exp_add]
    change Complex.exp (_ + -((a.S/16*frequency k:ℝ):ℂ)) • _ = _
    rw [add_neg_cancel,Complex.exp_zero,one_smul]
  change Pin.heat a ((b:ℂ) • e + Pin.gain a (a.fixedG z e)) = _
  rw [map_add,hx,← ContinuousLinearMap.mul_apply,(Pin.gain_pair a).1]
  rfl

open Decay Spatial
theorem visit_input_estimate (Z : Type) [MeasurableSpace Z] {δ B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (a : Contact Z δ) (z : Z),
      a.a = matrixHeat G hG → a.S = w^2 → Prepared (a.b.V z) w B →
      ∀ k : Grid 4, lowProbe k → ∀ᵐ u ∂ν, ‖visitInput a z k u‖ ≤ C := by
  obtain ⟨D,γ,hD,hγ,hc⟩ := Spatial.Warm.boost_scalar
  obtain ⟨κ,hκ,hk,_,hg⟩ := Contact.weighted_fixed_green (Ω := Z) hd hB hγ
  obtain ⟨E,hE,he⟩ := W_window hκ
  let L := D * Real.exp κ * (4/δ) * E
  refine ⟨Real.exp 8+(L+L),by unfold L; positivity,?_⟩
  intro w hw hu hp G hG a z ha hS hv k hprobe
  let e := torusOperatorMode 1 k
  let b := Real.exp (a.S/16*frequency k)
  have het : ∀ᵐ u ∂ν, ‖e u‖ = 1 := by
    filter_upwards [torusOperatorMode_coe (L:=1) k] with u hu
    unfold e
    rw [hu]
    simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
  have hb₀ : ‖(b:ℂ)‖ ≤ Real.exp 8 := by
    unfold b
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    have hf : 1+frequency k ≤ 129 := visit_frequency hprobe
    have hu' : a.S ≤ 1 := hS.trans_le (pow_le_one₀ hw.le hu)
    linarith only [mul_le_mul_of_nonneg_left hf a.positive.le,hu']
  let f := a.fixedG z e
  have hh (x : UnitTorus) : Spatial.W x w κ f ≤ (4/δ*w^2)*(E*w^2) := by
    refine (hg hw hu hp hG a z ha hS hv x _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (he hw hu (show 0*w ≤ κ/3 by linarith) zero_le_one x (e) ?_).trans_eq (mul_one _)
    filter_upwards [het] with u hu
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
  rw [visitInput,Lens.Pin.gain,ContinuousLinearMap.sub_apply]
  filter_upwards [h₁,h₂,het,Lp.coeFn_add ((b:ℂ) • e) (boost a.a a.positive f - boost Screen.iso a.positive f),
    Lp.coeFn_sub (boost a.a a.positive f) (boost Screen.iso a.positive f),Lp.coeFn_smul (b:ℂ) e] with u h₁ h₂ hu h₃ h₄ h₅
  change ‖(((b:ℂ) • e) + (boost a.a a.positive f - boost Screen.iso a.positive f) : UnitTorusL2) u‖ ≤ _
  rw [h₃,Pi.add_apply,h₅,Pi.smul_apply,h₄,Pi.sub_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add h₁ h₂)))
  rw [norm_smul,hu,mul_one]
  exact hb₀

theorem visit_input_uniform (Ω : Type) [MeasurableSpace Ω] (β : ℝ) (hb : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
      {B A : ℝ} {w : Input} {s : Gauge W φ m B A} {y : ℝ} (p : s.Shot y) (h : s.Room w),
      y ≤ -3 → ∀ z, ∀ k : Grid 4, lowProbe k → ∀ᵐ u ∂ν, ‖visitInput (h.contact p.bound p.arc) z k u‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := visit_input_estimate (ℕ → Ω) hb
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
