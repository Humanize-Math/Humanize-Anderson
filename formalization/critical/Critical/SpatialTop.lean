import Critical.SpatialWeights
import Critical.SpatialFixed
import Critical.RollingGreen
import Critical.AlarmMassSlices

/-! Initial data for the descending heat path. The screening symbol
of the last inverse can differ from the physical principal matrix.
Only the local size and the unscreened equation are passed downward. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t δ γ w B : ℝ} {G : KineticMatrix}

structure Top (b : Sample Z) (z : Z) (u : UnitTorusL2) (w κ A : ℝ) : Prop where
  dom : u ∈ UnitTorusDomain
  mass : ∀ x, W x w κ u ≤ w^2*A
  rhs : ∀ᵐ x ∂ν, ‖b.A z ⟨u,dom⟩ x‖ ≤ A/w^2

theorem Top.zero (b : Sample Z) (z : Z) (w κ : ℝ) (hA : 0 ≤ A) : Top b z 0 w κ A := by
  refine ⟨Submodule.zero_mem _,fun x => ?_,?_⟩
  · rw [W,map_zero,norm_zero]; positivity
  · change ∀ᵐ x ∂ν, ‖b.A z 0 x‖ ≤ A/w^2
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx
    rw [hx,Pi.zero_apply,norm_zero]
    positivity

theorem Top.mono {b : Sample Z} {z : Z} (h : Top b z u w κ A)
    (hle : A ≤ B) : Top b z u w κ B where
  dom := h.dom
  mass x := (h.mass x).trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  rhs := h.rhs.mono fun _ ht => ht.trans (div_le_div_of_nonneg_right hle (sq_nonneg _))

theorem corr_scalar :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {w κ : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      0 < κ → 2*Real.pi*κ ≤ γ/2 → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      (u : UnitTorusL2), ∀ᵐ x ∂ν, ‖Screen.corr (matrixHeat G hG) (w^2) u x‖ ≤
        (B/w^4 * Real.exp κ)*W x w κ u := by
  obtain ⟨L,γ,hL,hγ,hl⟩ := MatrixLine.exponential
  obtain ⟨D,hD,hr⟩ := Contact.weighted_row hγ hL
  refine ⟨D,γ,hD,hγ,?_⟩
  intro w κ hw hu hp hk h G hG u
  filter_upwards [Contact.corrVector_inner hG (sq_pos_of_pos hw) u] with x hx
  rw [← hx]
  have hv : ∀ᵐ p ∂ν, ‖Contact.corrVector hG (sq_pos_of_pos hw) x p‖ ≤
      L/w^6*Real.exp (-γ*(dist x p/w)) := by
    filter_upwards [Contact.corrVector_ae hG (sq_pos_of_pos hw) x] with p hz
    rw [hz,Complex.norm_conj]
    exact hl hG hw hu hp _ _
  exact (Contact.inner_weight (radial x w κ) _ _).trans
    (mul_le_mul_of_nonneg_right (hr hw x _ hv (-radial x w κ) κ (Contact.radial_left hw hu hk h x))
      (W_nn x w κ u))

theorem identityCube : matrixCube 1 (1/8) := by
  intro i j
  rw [sub_self,abs_zero]
  norm_num

theorem iso_eq : Screen.iso = matrixHeat 1 identityCube := by
  have he : massiveFrequency 1 = matrixSymbol 1 := funext fun k => (matrixSymbol_one k).symm
  unfold Screen.iso matrixHeat
  congr 1

theorem base_bound (y : Contact Z δ) (hu : y.S ≤ 1) : y.S ≤ 2*y.base := by
  have ht := y.positive
  have he : Real.exp (-y.S) ≤ 1/(y.S+1) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (Real.add_one_le_exp _)
  rw [y.base_eq]
  have hc : 1/(y.S+1) ≤ 1-y.S/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_of_le_one_right ht.le hu]
  linarith only [he,hc]

variable (y : Contact Z δ) (z : Z)

def data := ((y.base⁻¹:ℝ):ℂ) • unitVector

theorem data_bound (hw : 0 < w) (hu : w ≤ 1) (hS : y.S = w^2) :
    ∀ᵐ x ∂ν, ‖data y x‖ ≤ 2/w^2 := by
  have hs : y.S ≤ 1 := hS.le.trans (pow_le_one₀ hw.le hu)
  filter_upwards [Lp.coeFn_smul ((y.base⁻¹:ℝ):ℂ) unitVector,unit_ae] with x hx he
  rw [data,hx,Pi.smul_apply,he,smul_eq_mul,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr y.base_pos.le),← hS,← one_div,
    div_le_div_iff₀ y.base_pos y.positive,one_mul]
  exact base_bound y hs

end Critical.Shield.Spatial
