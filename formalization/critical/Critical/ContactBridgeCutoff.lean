import Critical.ContactBridgePair
import Critical.ContactBridgeFree
import Critical.ContactTailKernel

/-! A deterministic bound on every raw kernel, also at the final
post-insertion endpoint. The loss of four powers from two inverse
legs is recovered from the gap and the normalization of the field. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Decay Decay.MatrixLine Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {δ B γ w κ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

theorem raw_decay (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ D b : ℝ, 0 ≤ D ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ) (ω : Ω), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w B → ∀ x z : UnitTorus,
          ‖y.rawKernel (by norm_num : (0:ℝ) ≤ 1/4) ω (x,z)‖ ≤
            D/w^4*Real.exp (-b*(dist x z/w)) := by
  obtain ⟨M,γ,hM,hγ,hm⟩ := exponential
  obtain ⟨D,b,hD,hb,hp⟩ := pair_decay (Ω := Ω) hd hB
  refine ⟨D+M,min b γ,by positivity,by positivity,?_⟩
  intro w hw hu hπ G hG y ω ha ht hv x z
  have he {a : ℝ} (h : min b γ ≤ a) : Real.exp (-a*(dist x z/w)) ≤
      Real.exp (-(min b γ)*(dist x z/w)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))
  have hl := (hp hw hu hπ hG y ω ha ht hv x z).trans (mul_le_mul_of_nonneg_left
    (he (min_le_left _ _)) (by positivity))
  have hr := (hm hG hw hu hπ x z).trans (mul_le_mul_of_nonneg_left
    (he (min_le_right _ _)) (by positivity))
  rw [y.raw_sandwich,ContinuousLinearMap.sub_apply,inner_sub_right,y.free_pair hG ha,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg y.positive.le,ht]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hl hr))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem raw_cutoff (n : ℕ) (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ U : ℝ, 0 ≤ U ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ) (ω : Ω), y.a = matrixHeat G hG → y.S = w^2 →
        Prepared (y.b.V ω) w B → ∀ p,
          ‖y.rawKernel (by norm_num : (0:ℝ) ≤ 1/4) ω p‖ ≤
            U / w^4 * ShortTest.ShortAt.decay w 16 p.1 p.2 ^ n := by
  obtain ⟨D,b,hD,hb,h⟩ := raw_decay (Ω := Ω) hd hB
  let k := 16*n
  let A := (1+((k:ℝ)+1)/b)^k
  refine ⟨D*A,by unfold A; positivity,?_⟩
  rintro w hw hu hπ G hG y ω ha ht hv ⟨x,z⟩
  let q := dist x z/w
  have hq : 0 ≤ q := by unfold q; positivity
  have he : Real.exp (-b*q) ≤ A * (1/(1+q)^k) := by
    rw [neg_mul,Real.exp_neg,← mul_div_assoc A,mul_one,inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact one_add_pow_le_scaled_exp hb hq k
  refine ((h hw hu hπ hG y ω ha ht hv x z).trans
    (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq ?_
  simp only [ShortTest.ShortAt.decay,q,dist_comm z x,k,pow_mul,div_pow,one_pow]
  ring

end Critical.Trajectory.FirstContact.Contact
