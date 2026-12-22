import Critical.ContactQuarterScale
import Critical.ContactQuarterFree

/-! Exponential locality of the single-slot kernel with a quarter
of the heat reserved for the Fourier test. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Decay Decay.MatrixLine Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {δ B γ w κ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

theorem quarter_pair_decay (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ D b : ℝ, 0 ≤ D ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ) (ω : Ω), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w B → ∀ x z : UnitTorus,
          ‖⟪y.quarterVector x,y.G ω (y.quarterVector z)⟫_ℂ‖ ≤
            D/w^6*Real.exp (-b*(dist x z/w)) := by
  obtain ⟨C,γ,hC,hγ,hc⟩ := quarter_rows (Ω := Ω) (δ := δ)
  obtain ⟨κ,hk,hl,hr,hg⟩ := weighted_green (Ω := Ω) hd hB hγ
  refine ⟨C^2*Real.exp κ*2/δ,2*κ/3,by positivity,by positivity,?_⟩
  intro w hw hu hp G hG y ω ha ht hv x z
  let ψ := radial x w κ
  obtain ⟨h₁,h₂⟩ := hc hw hu hp hk hl hr hG y ha ht x z
  have h₃ := hg hw hu hp hG y ω ha ht hv x (y.quarterVector z)
  refine (inner_weight ψ _ _).trans ((mul_le_mul h₁
    (h₃.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) (norm_nonneg _)
      (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem quarter_decay (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ D b : ℝ, 0 ≤ D ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ) (ω : Ω), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w B → ∀ x z : UnitTorus,
          ‖y.rawKernel (le_refl (1/4:ℝ)) ω (x,z)‖ ≤
            D/w^4*Real.exp (-b*(dist x z/w)) := by
  obtain ⟨M,γ,hM,hγ,hm⟩ := bridge_decay
  obtain ⟨D,b,hD,hb,hp⟩ := quarter_pair_decay (Ω := Ω) hd hB
  refine ⟨D+M,min b γ,by positivity,by positivity,?_⟩
  intro w hw hu hπ G hG y ω ha ht hv x z
  have he {a : ℝ} (h : min b γ ≤ a) : Real.exp (-a*(dist x z/w)) ≤
      Real.exp (-(min b γ)*(dist x z/w)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))
  have hl := (hp hw hu hπ hG y ω ha ht hv x z).trans (mul_le_mul_of_nonneg_left
    (he (min_le_left _ _)) (by positivity))
  have hr := (hm hG hw hu hπ x z).trans (mul_le_mul_of_nonneg_left
    (he (min_le_right _ _)) (by positivity))
  rw [y.quarter_sandwich,ContinuousLinearMap.sub_apply,inner_sub_right,y.quarter_free_pair hG ha,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg y.positive.le,ht]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hl hr))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

end Critical.Trajectory.FirstContact.Contact
