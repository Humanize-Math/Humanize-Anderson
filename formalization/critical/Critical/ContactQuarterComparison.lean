import Critical.ContactQuarterNear

/-! Locality at the first spatial endpoint. For distant second
endpoints, the single-kernel estimate suffices. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Shield Shield.Alarm Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] {δ B H c : ℝ}

theorem quarter_comparison (hd : 0 < δ) (hB : 0 ≤ B) (hH : 0 < H) (h : 0 < c) :
    ∃ D b : ℝ, 0 < D ∧ 0 < b ∧
    ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (y : Contact Ω δ), y.a = matrixHeat G hG → y.S = w^2 →
      ∀ ω ν : Ω, Prepared (y.b.V ω) w B → Prepared (y.b.V ν) w B →
      ∀ {x z : UnitTorus} {R : ℝ}, 0 ≤ R →
      FormError (y.b.A ω) (y.b.A ν) (w^2) (H*Real.exp (-(c*(R/w)))) (testing (R/4) x) →
      w^4*‖y.rawKernel (le_refl (1/4:ℝ)) ω (x,z) -
        y.rawKernel (le_refl (1/4:ℝ)) ν (x,z)‖ ≤ D*Real.exp (-(b*(R/w))) := by
  obtain ⟨C,M,b,hC,hM,hb,hn⟩ := quarter_near (Ω := Ω) hd hB
  obtain ⟨A,a,hA,ha,hf⟩ := quarter_decay (Ω := Ω) hd hB
  let s := min (min b c) (a/256)
  have hs : 0 < s := by unfold s; positivity
  refine ⟨C+M*H+(2*A+1),s,by positivity,hs,?_⟩
  intro w hw hu hπ G hG y hy ht ω ν hp hq x z R hr he
  have hh : 0 ≤ R/w := by positivity
  by_cases hx : dist x z ≤ R/256
  · have hv := hn hw hu hπ hG y hy ht ω ν hp hq hx (by positivity) he
    have hu' {r : ℝ} (hle : s ≤ r) : Real.exp (-(r*(R/w))) ≤ Real.exp (-(s*(R/w))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle hh))
    refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le))
    rw [add_mul,← mul_assoc M]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu' ((min_le_left _ _).trans
      (min_le_left _ _))) hC) (mul_le_mul_of_nonneg_left (hu' ((min_le_left _ _).trans
      (min_le_right _ _))) (by positivity))
  · have h₁ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (not_le.mp hx).le hw.le) ha.le
    have h₂ := mul_le_mul_of_nonneg_right (show s ≤ a/256 from min_le_right _ _) hh
    rw [show a * (R/256/w) = a/256 * (R/w) by ring] at h₁
    have h₃ : Real.exp (-a*(dist x z/w)) ≤ Real.exp (-(s*(R/w))) :=
      Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (h₂.trans h₁))
    have hv (t : Ω) (h' : Prepared (y.b.V t) w B) :
        w^4*‖y.rawKernel (le_refl (1/4:ℝ)) t (x,z)‖ ≤ A*Real.exp (-(s*(R/w))) := by
      refine (mul_le_mul_of_nonneg_left (hf hw hu hπ hG y t hy ht h' x z)
        (by positivity : 0 ≤ w^4)).trans ?_
      rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 4 hw.ne')]
      exact mul_le_mul_of_nonneg_left h₃ hA
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ w^4)).trans ?_
    rw [mul_add]
    refine (add_le_add (hv ω hp) (hv ν hq)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hC,mul_nonneg hM hH.le]) (Real.exp_pos _).le

end Critical.Trajectory.FirstContact.Contact
