import Critical.TangentThermalPrecost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalPreimageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1450000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



open RealAxis.HeatSymbol
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i j : ℕ}
local notation "H" => UnitTorusL2

theorem patch_source (h : s.Room w) {u t : ℝ} (hi : i ≤ j) (hj : j ≤ s.grid.k)
    (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j)
    (ha : 2 ≤ A) (z : ℕ → Ω) (x : UnitTorus)
    (hv : h.Vacant z x (A^2*Real.exp t)
      (2*((h.contact (hi.trans hj) hu).S/16)) i j)
    {C γ : ℝ} (hc : 0 ≤ C) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/12800)
    (hw : (h.contact (hi.trans hj) hu).S ≤ Real.exp t^2)
    (g : H) (hg : ‖g‖ ≤ C*(Real.exp t)⁻¹^2)
    {v : UnitTorusDomain} (hv' : Screen.Supported v (testing (A^2*Real.exp t) x))
    (he : ‖g-(v:H)‖ ≤ C*(Real.exp t)⁻¹^2*Real.exp (-(γ*A^2))) :
    let b := h.contact (hi.trans hj) hu
    let a := h.contact hj ht
    let L := |q.setup.loss.K*q.setup.M|
    Tight (warm_pos b.positive) x (2*(A^2*Real.exp t)) (2*L*C*A/b.S^2)
      (17*L*C*A/b.S^2*Real.exp (-(γ*A^2))) ((a.b.V z-b.b.V z) g) := by
  intro b a L
  have hr : Real.sqrt (s.grid.t j) ≤ A^2*Real.exp t := by
    have hu' := (s.grid.onArc hj ht).before
    change s.grid.t j ≤ time (-t) at hu'
    rw [time,neg_neg] at hu'
    exact (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu'⟩).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith only [ha])))
  have hd := h.patch_preimage (warm_pos b.positive) hi hv hv' hg he hr hj
  rw [h.potential,h.potential] at hd
  have h₀ : C*(Real.exp t)⁻¹^2 ≤ C/b.S := by
    rw [inv_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hc b.positive hw
  have hx := patch_scale b.positive (Shot.price_nonneg s i j) ((norm_nonneg _).trans hg)
    ((norm_nonneg _).trans he) (by unfold leak; positivity : 0 ≤ leak ⌊A⌋₊)
    (Real.exp_pos (-(γ*A^2))).le (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))
    (patch_price h (hi.trans hj) hu hj) h₀ le_rfl (patch_leak ha hγ')
  obtain ⟨f,hf,hf',he'⟩ := hd
  exact ⟨f,hf,hf'.trans hx.1,he'.trans hx.2⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
