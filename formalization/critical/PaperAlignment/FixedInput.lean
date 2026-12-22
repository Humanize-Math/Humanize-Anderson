import PaperAlignment.FixedDecay
import Critical.TransitArcVisitInput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable (H : KineticMatrix) (hH : matrixCube H (1/8)) (R : Operator)

def fixedInput (k : Grid 4) : UnitTorusL2 :=
  let e := torusOperatorMode 1 k
  let b := Real.exp (a.S/16*frequency k)
  (b:ℂ) • e + (boost a.a a.positive - boost (matrixHeat H hH) a.positive) (R e)

theorem fixed_input_heat (k : Grid 4) :
    Pin.heat a (fixedInput a H hH R k) =
    (1-( (matrixHeat H hH).L a.s - a.a.L a.s )*R) (torusOperatorMode 1 k) := by
  let e := torusOperatorMode 1 k
  let b := Real.exp (a.S/16*frequency k)
  have hx : Pin.heat a ((b:ℂ) • e) = e := by
    unfold Pin.heat e b
    rw [map_smul,torusFourierHeat_apply_unit_mode,smul_smul,torusHeatSymbol,
      Complex.ofReal_exp,← Complex.exp_add]
    change Complex.exp (_ + -((a.S/16*frequency k:ℝ):ℂ)) • _ = _
    rw [add_neg_cancel,Complex.exp_zero,one_smul]
  rw [fixedInput,map_add,hx,ContinuousLinearMap.sub_apply,map_sub]
  unfold Pin.heat
  rw [heat_boost,heat_boost,a.corr_eq,a.corr_eq,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply]
  change e + _ = e - _
  abel

open Decay Spatial
theorem fixed_input_estimate (Z : Type) [MeasurableSpace Z] {δ B : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (a : Contact Z δ) (z : Z),
      a.a = matrixHeat G hG → a.S = w^2 →
      ∀ {H : KineticMatrix} (hH : matrixCube H (1/8)) (R : Operator),
      IsDomainInverse ((matrixHeat H hH).screened a.s (a.b.A z)) R →
      (∀ x : UnitTorusDomain, δ/2/a.S*‖(x:UnitTorusL2)‖^2 ≤
        (⟪(matrixHeat H hH).screened a.s (a.b.A z) x,(x:UnitTorusL2)⟫_ℂ).re) →
      Prepared (a.b.V z) w B →
      ∀ k : Grid 4, lowProbe k → ∀ᵐ u ∂ν, ‖fixedInput a H hH R k u‖ ≤ C := by
  obtain ⟨D,γ,hD,hγ,hc⟩ := Spatial.Warm.boost_scalar
  obtain ⟨κ,hκ,hk,_,hg⟩ := Contact.weighted_reference (Ω := Z) hd hB hγ
  obtain ⟨E,hE,he⟩ := W_window hκ
  let L := D * Real.exp κ * (4/δ) * E
  refine ⟨Real.exp 8+(L+L),by unfold L; positivity,?_⟩
  intro w hw hu hp G hG a z ha hS H hH R hinv hgap hv k hprobe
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
  let f := R e
  have hh (x : UnitTorus) : Spatial.W x w κ f ≤ (4/δ*w^2)*(E*w^2) := by
    refine (hg hw hu hp hG a z ha hS hH R hinv hgap hv x _).trans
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
  have h₂ := hb (matrixHeat H hH) ⟨H,hH,rfl⟩
  rw [fixedInput,ContinuousLinearMap.sub_apply]
  filter_upwards [h₁,h₂,het,Lp.coeFn_add ((b:ℂ) • e) (boost a.a a.positive f - boost (matrixHeat H hH) a.positive f),
    Lp.coeFn_sub (boost a.a a.positive f) (boost (matrixHeat H hH) a.positive f),Lp.coeFn_smul (b:ℂ) e] with u h₁ h₂ hu h₃ h₄ h₅
  change ‖(((b:ℂ) • e) + (boost a.a a.positive f - boost (matrixHeat H hH) a.positive f) : UnitTorusL2) u‖ ≤ _
  rw [h₃,Pi.add_apply,h₅,Pi.smul_apply,h₄,Pi.sub_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add h₁ h₂)))
  rw [norm_smul,hu,mul_one]
  exact hb₀


end Shot
end Gauge
end Critical.Shield.Method.Vary
