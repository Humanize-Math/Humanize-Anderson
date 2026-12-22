import Critical.AlarmLocalPassage

/-! A square root of the actual spatial multiplication in each
insertion. The mask is taken after applying the truncated heat. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace HalfMask

def root (m : C(UnitTorus,ℝ)) : C(UnitTorus,ℝ) :=
  ⟨fun x => Real.sqrt (m x),Real.continuous_sqrt.comp m.continuous⟩

theorem point (m : C(UnitTorus,ℝ)) (u : UnitTorusL2) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), (Screen.multiplication m u) z = (m z:ℂ)*u z :=
  torusMultiplication_coe
    ⟨fun z => (m z:ℂ),Complex.continuous_ofReal.comp m.continuous⟩ u

theorem symmetric (m : C(UnitTorus,ℝ)) (u v : UnitTorusL2) :
    ⟪Screen.multiplication m u,v⟫_ℂ = ⟪u,Screen.multiplication m v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [point m u,point m v] with x hx hy
  rw [hx,hy,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]

theorem commute (m n : C(UnitTorus,ℝ)) (u : UnitTorusL2) :
    Screen.multiplication m (Screen.multiplication n u) =
      Screen.multiplication n (Screen.multiplication m u) := by
  apply Lp.ext
  filter_upwards [point m (Screen.multiplication n u),point n (Screen.multiplication m u),
    point m u,point n u] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

theorem detect (m n : C(UnitTorus,ℝ)) (u : UnitTorusL2)
    (hu : Screen.multiplication n (Screen.multiplication (root m) u) ≠ 0) :
    ∃ x, n x ≠ 0 ∧ m x ≠ 0 := by
  by_contra! h
  apply hu
  apply Lp.ext
  filter_upwards [point n (Screen.multiplication (root m) u),point (root m) u,
    Lp.coeFn_zero ℂ 2 volume] with x hx hy hz
  rw [hx,hy,hz]
  by_cases hn : n x = 0
  · simp [hn]
  · simp [root,h x hn]

theorem contract (m : C(UnitTorus,ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) (u : UnitTorusL2) :
    ‖Screen.multiplication m u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [point m u] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hm x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm x).2

theorem gram (m : C(UnitTorus,ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1) (u v : UnitTorusL2) :
    ⟪Screen.multiplication (root m) u,Screen.multiplication (root m) v⟫_ℂ =
      ⟪u,Screen.multiplication m v⟫_ℂ := by
  have he : Screen.multiplication (root m) (Screen.multiplication (root m) v) =
      Screen.multiplication m v := by
    apply Lp.ext
    filter_upwards [point (root m) (Screen.multiplication (root m) v),point (root m) v,
      point m v] with x hx hy hz
    rw [hx,hy,hz,← mul_assoc,← Complex.ofReal_mul,← sq]
    change (↑(Real.sqrt (m x)^2):ℂ) * v x = _
    rw [Real.sq_sqrt (hm x).1]
  rw [symmetric,he]

def op (r : ℝ) (m : C(UnitTorus,ℝ)) (Φ : UnitTorusOperator) : UnitTorusOperator :=
  ((Real.sqrt r:ℝ):ℂ) • (Screen.multiplication (root m) * Φ)

theorem op_norm {r : ℝ} (m : C(UnitTorus,ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1)
    {Φ : UnitTorusOperator} (hΦ : ‖Φ‖ ≤ 1) : ‖op r m Φ‖ ≤ Real.sqrt r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [op,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((contract _ ?_ _).trans
    ((Φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hΦ))) (Real.sqrt_nonneg _)
  exact fun z => ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (hm z).2⟩

theorem op_gram {M T t : ℝ} (h : 0 ≤ M*(T/t))
    (m : C(UnitTorus,ℝ)) (hm : ∀ x, m x ∈ Set.Icc (0:ℝ) 1)
    (Φ : UnitTorusOperator) (u v : UnitTorusL2) :
    ⟪op (M*(T/t)) m Φ u,op (M*(T/t)) m Φ v⟫_ℝ =
      T*(⟪u,Screen.correction M t Φ (Screen.multiplication m) v⟫_ℂ).re := by
  simp only [real_pair,op,Screen.correction,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,gram m hm,ContinuousLinearMap.adjoint_inner_right]
  rw [← mul_assoc,← sq,Real.sq_sqrt h]
  ring

end HalfMask
end Critical.Shield.Alarm
