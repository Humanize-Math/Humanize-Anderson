import Critical.SpatialRead
import Critical.MeterPlane
import Critical.CubeLift

/-! A Fourier character has the same pointwise norm as the constant
forcing. Apply the weighted inverse estimate before taking any limit. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance planeTopFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance planeTopProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t δ γ w B D : ℝ} {G : KineticMatrix}


variable (k : Grid 4)

def planeData (y : Contact Z δ) :=
  ((y.S⁻¹:ℝ):ℂ) • torusOperatorMode 1 k

theorem planeData_bound (y : Contact Z δ) (hS : y.S = w^2) :
    ∀ᵐ x ∂ν, ‖planeData k y x‖ ≤ 2/w^2 := by
  filter_upwards [Lp.coeFn_smul ((y.S⁻¹:ℝ):ℂ) (torusOperatorMode 1 k),
    torusOperatorMode_coe (L:=1) k] with x hx he
  rw [planeData,hx,Pi.smul_apply,he,smul_eq_mul,norm_mul,Cube.mode_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr y.positive.le),hS,← one_div]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem plane_top_from (hκ : 0 < κ) (hd : 0 < δ) (hD : 0 ≤ D) (hc : RowBound γ D)
    (hk : 2*Real.pi*κ ≤ γ/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z δ) (z : Z)
        (R : UnitTorusOperator), y.S = w^2 →
      IsDomainInverse ((matrixHeat G hG).screened y.s (y.b.A z)) R →
      (∀ x u, W x w κ (R u) ≤ (4/δ*w^2)*W x w κ u) →
      Top y.b z (R (planeData k y)) w κ A := by
  obtain ⟨E,hE,he⟩ := W_window hκ
  let L := 4/δ*(E*2)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨max L (2+D*Real.exp κ*L),hl.trans (le_max_left _ _),?_⟩
  intro w hw hu hp G hG y z R hS hr h
  let v := R (planeData k y)
  have h₀ (x) : W x w κ (planeData k y) ≤ E*2 := by
    refine (he hw hu (show 0*w ≤ κ/3 by linarith) (by positivity : 0 ≤ 2/w^2) x _ ?_).trans_eq ?_
    · filter_upwards [planeData_bound k y hS] with p hz
      simpa [window] using hz
    · field_simp; ring
  have hm (x) : W x w κ v ≤ w^2*L :=
    (h x _).trans ((mul_le_mul_of_nonneg_left (h₀ x)
      (by positivity : 0 ≤ 4/δ*w^2)).trans_eq (by unfold L; ring))
  refine ⟨hr.inDomain _,fun x => (hm x).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)),?_⟩
  have hv : y.b.A z ⟨R (planeData k y),hr.inDomain _⟩ =
      planeData k y - Screen.corr (matrixHeat G hG) (w^2) v := by
    rw [← hS,y.corr_eq,eq_sub_iff_add_eq]
    exact hr.apply_inverse _
  rw [hv]
  filter_upwards [Lp.coeFn_sub (planeData k y) (Screen.corr (matrixHeat G hG) (w^2) v),
    hc hw hu hp hκ hk hG v,planeData_bound k y hS] with x hx h₁ h₂
  rw [hx,Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add h₂
    (h₁.trans (mul_le_mul_of_nonneg_left (hm x) (by positivity)))).trans ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg w))
  exact le_of_eq (by field_simp; ring)


theorem top_plane (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z δ) (z : Z),
      y.a = matrixHeat G hG → y.S = w^2 → Prepared (y.b.V z) w B →
      Top y.b z (y.plane k z) w κ A := by
  obtain ⟨D,γ,hD,hγ,hc⟩ := corr_scalar
  obtain ⟨κ,hκ,hk,_,hg⟩ := Contact.weighted_green (Ω := Z) hd hB hγ
  obtain ⟨A,hA,h⟩ := plane_top_from (Z := Z) k hκ hd hD (γ := γ) hc hk
  refine ⟨κ,A,hκ,hA,?_⟩
  intro w hw hu hp G hG y z ha hS hv
  have hi := y.inverse z
  rw [Contact.T,ha] at hi
  have hh := h hw hu hp hG y z (y.G z) hS hi (fun x u =>
    (hg hw hu hp hG y z ha hS hv x u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by norm_num : (2:ℝ) ≤ 4) hd.le) (sq_nonneg w)) (W_nn x w κ u)))
  rw [planeData,map_smul] at hh
  exact hh


end Critical.Shield.Spatial
