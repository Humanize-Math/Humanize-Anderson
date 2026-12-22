import Critical.TangentThermalDiscovery

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalBridgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

open Alarm Alarm.Mass
variable (b : Contact Z δ)


local notation "Op" => UnitTorusOperator
local notation "Ends" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body


variable (z : Z) {P F : ℝ} 

private theorem transfer_side (v : State) (D U : Op) (h : U = sandwich b z v D)
    {f g : UnitTorusL2} {C K : ℝ} (hf : ‖f‖ ≤ C) (hg : ‖g‖ ≤ K)
    (hP : 1 ≤ P) (hu : ‖b.G z‖ ≤ P) (hV : ‖b.b.V z‖ ≤ P^7) (ht : b.S⁻¹ ≤ P^6)
    {L : ℝ} (hL : ‖kinetic v‖ + ‖D‖ ≤ L) :
    ‖((b.base^2:ℝ):ℂ)*⟪f,U g⟫_ℂ‖ ≤ P*C*(24*P^8*L*K) := by
  have hp := zero_lt_one.trans_le hP
  have hc := (norm_nonneg _).trans hf
  have hl := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hL
  have hh := (marked_price b z v D hP hu hV ht).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  rw [h,entry,norm_neg]
  change ‖⟪b.G z f,markedLeg b z v D g⟫_ℂ‖ ≤ _
  exact (norm_inner_le_norm _ _).trans (mul_le_mul
    (((b.G z).le_of_opNorm_le hu _).trans (mul_le_mul_of_nonneg_left hf hp.le))
    (((markedLeg b z v D).le_of_opNorm_le hh _).trans
      (mul_le_mul_of_nonneg_left hg (by positivity))) (norm_nonneg _) (by positivity))



theorem patch_bridge (v : State) (D U : Op) (h : U = sandwich b z v D)
    {f f' g g' : UnitTorusL2} {C E L : ℝ} (hf : ‖f'‖ ≤ C) (hg : ‖g'‖ ≤ C)
    (hx : ‖f-f'‖ ≤ C*E) (hy : ‖g-g'‖ ≤ C*E) (he : E ≤ 1)
    (hP : 1 ≤ P) (hu : ‖b.G z‖ ≤ P) (hV : ‖b.b.V z‖ ≤ P^7) (ht : b.S⁻¹ ≤ P^6)
    (hL : ‖kinetic v‖ + ‖D‖ ≤ L) :
    ‖((b.base^2:ℝ):ℂ)*⟪f,U g⟫_ℂ - ((b.base^2:ℝ):ℂ)*⟪f',U g'⟫_ℂ‖ ≤ 72*P^9*C^2*E*L := by
  have hh : ‖g‖ ≤ 2*C := by
    have hc := (norm_nonneg _).trans hg
    have hw := (norm_add_le (g-g') g').trans (add_le_add hy hg)
    rw [sub_add_cancel] at hw
    linarith only [hw,mul_le_of_le_one_right hc he]
  have h₀ := transfer_side b z v D U h hx hh hP hu hV ht hL
  have h₁ := transfer_side b z v D U h hf hy hP hu hV ht hL
  have h₂ := (norm_add_le _ _).trans (add_le_add h₀ h₁)
  rw [map_sub,inner_sub_left,inner_sub_right,mul_sub,mul_sub,sub_add_sub_cancel] at h₂
  exact h₂.trans_eq (by ring)

end Critical.Shield.Method.Vary.Gauge.Shot
