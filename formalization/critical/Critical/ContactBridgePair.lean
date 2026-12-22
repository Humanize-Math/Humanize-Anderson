import Critical.ContactBridgeTransfer
import Critical.ContactBridgeScale

/-! Transfer the exponential weight between two point evaluations.
The constants are independent of the contact radius and of the realization. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {δ B γ w κ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

theorem inner_weight (ψ : C(UnitTorus,ℝ)) (u v : UnitTorusL2) :
    ‖⟪u,v⟫_ℂ‖ ≤ ‖Decay.weight (-ψ) u‖*‖Decay.weight ψ v‖ := by
  have he : Decay.weight ψ (Decay.weight (-ψ) u) = u := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ)
      (Decay.weight (-ψ) u),torusMultiplication_coe (unitTorusExponentialWeight (-ψ)) u]
        with z hz ht
    rw [Decay.weight,hz,Decay.weight,ht,← mul_assoc]
    change (Real.exp (ψ z):ℂ) * (Real.exp (-(ψ z)):ℂ) * u z = u z
    rw [← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  have h := norm_inner_le_norm (𝕜 := ℂ) (Decay.weight (-ψ) u) (Decay.weight ψ v)
  rwa [weight_sym,he] at h

theorem radial_left (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (h : 2*Real.pi*κ ≤ γ/2) (x u : UnitTorus) :
    (-radial x w κ) u ≤ κ + γ/2*(dist x u/w) := by
  rw [radial,neg_neg]
  refine (screeningDistanceWeight_bounds x u hw hu hk.le).2.trans ?_
  rw [dist_comm u x,show κ/w*(w+2*Real.pi*dist x u) =
    κ+2*Real.pi*κ*(dist x u/w) by field_simp; ring]
  exact add_le_add_left (mul_le_mul_of_nonneg_right h (div_nonneg dist_nonneg hw.le)) κ

theorem radial_right (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (h : 2*κ/3 ≤ γ/2) (x z u : UnitTorus) :
    radial x w κ u ≤ -(2*κ/3)*(dist x z/w)+γ/2*(dist z u/w) := by
  refine (neg_le_neg (screeningDistanceWeight_bounds x u hw hu hk.le).1).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (dist_triangle x u z) hw.le) (by positivity : 0 ≤ 2*κ/3)
  rw [dist_comm x u,dist_comm u z,add_div,mul_add] at h₁
  rw [show κ/w*(2*dist u x/3) = 2*κ/3*(dist u x/w) by ring]
  linarith only [h₁,mul_le_mul_of_nonneg_right h
    (div_nonneg (dist_nonneg : 0 ≤ dist z u) hw.le)]

theorem pair_decay (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ D b : ℝ, 0 ≤ D ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ) (ω : Ω), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w B → ∀ x z : UnitTorus,
          ‖⟪y.bridgeVector x,y.G ω (y.bridgeVector z)⟫_ℂ‖ ≤
            D/w^6*Real.exp (-b*(dist x z/w)) := by
  obtain ⟨M,γ,hM,hγ,hm⟩ := bridge_decay
  obtain ⟨C,hC,hc⟩ := weighted_row hγ hM
  obtain ⟨κ,hk,hl,hr,hg⟩ := weighted_green (Ω := Ω) hd hB hγ
  refine ⟨C^2*Real.exp κ*2/δ,2*κ/3,by positivity,by positivity,?_⟩
  intro w hw hu hp G hG y ω ha ht hv x z
  have hvect (a : UnitTorus) : ∀ᵐ u ∂(volume : Measure UnitTorus),
      ‖y.bridgeVector a u‖ ≤ M/w^6*Real.exp (-γ*(dist a u/w)) := by
    filter_upwards [y.bridge_ae hG ha a] with u hu'
    rw [hu',Complex.norm_conj,ht]
    exact hm hG hw hu hp _ _
  let ψ := radial x w κ
  have h₁ := hc hw x _ (hvect x) (-ψ) κ (radial_left hw hu hk hl x)
  have h₂ := hc hw z _ (hvect z) ψ _ (radial_right hw hu hk hr x z)
  have h₃ := hg hw hu hp hG y ω ha ht hv x (y.bridgeVector z)
  refine (inner_weight ψ _ _).trans ((mul_le_mul h₁
    (h₃.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) (norm_nonneg _)
      (by positivity)).trans_eq ?_)
  field_simp
  ring

end Critical.Trajectory.FirstContact.Contact
