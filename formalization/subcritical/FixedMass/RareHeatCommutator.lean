import FixedMass.RareKernelCommutator
import FixedMass.PhysicalHeatKernelForm
import PAM4D.PhysicalDiagram

/-! Exponential row and column heat moments and the terminal smoothing
cutoff commutator on the unit torus. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem euclideanHeat_weight_le_doubled {α r β : ℝ} (hα : 0 < α) (hr : 0 < r)
    {d : ℝ} (z : Coordinates 4) (hd : d^2 ≤ squareSum z) :
    Real.exp (β*(d/r))*euclideanHeat4 (α*r^2) z ≤
      (4*Real.exp (2*α*β^2))*euclideanHeat4 (2*(α*r^2)) z := by
  let t := α*r^2
  have ht : 0 < t := by dsimp [t]; positivity
  let p := d/r
  have hP : d^2/(8*t) = p^2/(8*α) := by
    dsimp only [t,p]
    field_simp [hα.ne',hr.ne']
    <;> ring <;> simp
  have hD : β*p-2*α*β^2 ≤ d^2/(8*t) := by
    rw [hP,le_div_iff₀ (by positivity : 0 < 8*α)]
    nlinarith only [sq_nonneg (p-4*α*β)]
  have hZ := hD.trans (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ 8*t))
  have hExp : β*p + -(squareSum z)/(4*t) ≤ 2*α*β^2 + -(squareSum z)/(4*(2*t)) := by
    have hSplit : -(squareSum z)/(4*t) =
        -(squareSum z)/(8*t) + -(squareSum z)/(4*(2*t)) := by
      field_simp [ht.ne']
      <;> ring
    rw [hSplit]
    simp only [neg_div]
    linarith only [hZ]
  change Real.exp (β*p)*euclideanHeat4 t z ≤ _
  rw [euclideanHeat4,euclideanHeat4]
  have hF : ((4*Real.pi*(2*t))^2)⁻¹ = (1/4)*((4*Real.pi*t)^2)⁻¹ := by
    field_simp [Real.pi_ne_zero,ht.ne']
    <;> ring
  rw [hF]
  calc
    _ = ((4*Real.pi*t)^2)⁻¹*Real.exp (β*p + -(squareSum z)/(4*t)) := by rw [Real.exp_add]; ring
    _ ≤ ((4*Real.pi*t)^2)⁻¹*Real.exp (2*α*β^2 + -(squareSum z)/(4*(2*t))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem compactUnitHeat_weight_le_doubled {α r β : ℝ} (hα : 0 < α) (hr : 0 < r)
    (x : UnitTorus) :
    compactTorusHeat4 1 (α*r^2) x * Real.exp (β*(dist x 0/r)) ≤
      (4*Real.exp (2*α*β^2))*compactTorusHeat4 1 (2*(α*r^2)) x := by
  let t := α*r^2
  let u := torusRepresentative4 1 x
  let d := dist x (0 : UnitTorus)
  let A := Real.exp (β*(d/r))
  let B := 4*Real.exp (2*α*β^2)
  have hA : 0 ≤ A := Real.exp_pos _ |>.le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 0 < 2*t := by positivity
  have hLift (k : Grid 4) : d^2 ≤ squareSum (u+gridPoint 1 k) := by
    let z := u+gridPoint 1 k
    have hz : torusProjection4 1 z = x :=
      (torusProjection4_add_grid 1 u k).trans (torusProjection4_representative 1 x)
    have h := torusProjection4_dist_le_lift 1 z
    rw [hz] at h
    have hSq := sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg (squareSum z)) |>.2 h
    rwa [Real.sq_sqrt (squareSum_nonneg z)] at hSq
  have hRaw : ENNReal.ofReal A*periodHeat4 1 t u ≤ ENNReal.ofReal B*periodHeat4 1 (2*t) u := by
    unfold periodHeat4 periodize
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (euclideanHeat_weight_le_doubled hα hr _ (hLift k))
  change periodHeat4Real 1 t u*A ≤ B*periodHeat4Real 1 (2*t) u
  rw [mul_comm _ A]
  simpa only [periodHeat4Real,ENNReal.toReal_mul,ENNReal.toReal_ofReal hA,ENNReal.toReal_ofReal hB]
    using ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (periodHeat4_finite zero_lt_one ht' u)).ne hRaw

theorem torusHeatKernel_exponential_schur {α r β : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (∀ x : UnitTorus, (∫ y : UnitTorus, ‖torusHeatKernel 1 (α*r^2) (x,y)‖*
      Real.exp (β*(dist x y/r))) ≤ 4*Real.exp (2*α*β^2)) ∧
    (∀ y : UnitTorus, (∫ x : UnitTorus, ‖torusHeatKernel 1 (α*r^2) (x,y)‖*
      Real.exp (β*(dist x y/r))) ≤ 4*Real.exp (2*α*β^2)) := by
  let t := α*r^2
  let C := 4*Real.exp (2*α*β^2)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 0 < 2*t := by positivity
  let K := physicalHeatKernelContinuous (L := 1) t ht
  let K' := physicalHeatKernelContinuous (L := 1) (2*t) ht'
  let F (z : UnitTorus × UnitTorus) := ‖K z‖*Real.exp (β*(dist z.1 z.2/r))
  let G (z : UnitTorus × UnitTorus) := C*‖K' z‖
  have hF : Continuous F := K.continuous.norm.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _)))
  have hG : Continuous G := continuous_const.mul K'.continuous.norm
  have hFG (x y : UnitTorus) : F (x,y) ≤ G (x,y) := by
    change ‖(compactTorusHeat4 1 t (x-y) : ℂ)‖*Real.exp (β*(dist x y/r)) ≤
      C*‖(compactTorusHeat4 1 (2*t) (x-y) : ℂ)‖
    have h₁ : 0 ≤ compactTorusHeat4 1 t (x-y) := periodHeat4Real_nonneg _ _ _
    have h₂ : 0 ≤ compactTorusHeat4 1 (2*t) (x-y) := periodHeat4Real_nonneg _ _ _
    rw [Complex.norm_real,Real.norm_of_nonneg h₁,
      Complex.norm_real,Real.norm_of_nonneg h₂,← dist_sub_right x y y,sub_self]
    exact compactUnitHeat_weight_le_doubled hα hr (x-y)
  have hG' (x y : UnitTorus) : G (x,y) = C*compactTorusHeat4 1 (2*t) (x-y) := by
    change C*‖(compactTorusHeat4 1 (2*t) (x-y) : ℂ)‖ = _
    have h₂ : 0 ≤ compactTorusHeat4 1 (2*t) (x-y) := periodHeat4Real_nonneg _ _ _
    rw [Complex.norm_real,Real.norm_of_nonneg h₂]
  constructor
  · intro x
    let e : UnitTorus → UnitTorus × UnitTorus := fun y => (x,y)
    have he : Continuous e := continuous_const.prodMk continuous_id
    change (∫ y : UnitTorus, (F ∘ e) y) ≤ C
    calc
      _ ≤ ∫ y : UnitTorus, (G ∘ e) y := integral_mono
        ((hF.comp he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hG.comp he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hFG x)
      _ = C := by
        change (∫ y : UnitTorus, G (x,y)) = _
        simp_rw [hG',integral_const_mul,
          show ∀ y : UnitTorus, compactTorusHeat4 1 (2*t) (x-y) =
            compactTorusHeat4 1 (2*t) (y-x) by
              intro y; rw [← neg_sub,compactTorusHeat4_even]]
        rw [integral_sub_right_eq_self,compactTorusHeat4_mass 1 ht',mul_one]
  · intro y
    let e : UnitTorus → UnitTorus × UnitTorus := fun x => (x,y)
    have he : Continuous e := continuous_id.prodMk continuous_const
    change (∫ x : UnitTorus, (F ∘ e) x) ≤ C
    calc
      _ ≤ ∫ x : UnitTorus, (G ∘ e) x := integral_mono
        ((hF.comp he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hG.comp he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun x => hFG x y)
      _ = C := by
        change (∫ x : UnitTorus, G (x,y)) = _
        simp_rw [hG',integral_const_mul]
        rw [integral_sub_right_eq_self,compactTorusHeat4_mass 1 ht',mul_one]

theorem norm_terminalSmoothing_commutator_le {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (χ : C(UnitTorus,ℂ)) (hχ : ∀ x, conj (χ x) = χ x)
    (κ : ℝ≥0) (hκ : LipschitzWith κ χ) :
    let M := torusMultiplication χ
    let S := terminalSmoothing α (r^2) hα.le (pow_pos hr 2)
    ‖M*S-S*M‖ ≤ (4*Real.exp (2*α))*(κ : ℝ)*r := by
  intro M S
  let t := α*r^2
  have ht : 0 < t := by dsimp [t]; positivity
  have hK : Continuous (torusHeatKernel 1 t) := (physicalHeatKernelContinuous (L := 1) t ht).continuous
  obtain ⟨hRow,hCol⟩ := torusHeatKernel_exponential_schur (β := 1) hα hr
  let B := torusHeatKernel_bounded (L := 1) ht
  have h := norm_torusKernel_cutoff_commutator_le hK B.choose_spec.1 B.choose_spec.2 hr
    (by norm_num : (0 : ℝ) < 1) (by positivity : 0 ≤ 4*Real.exp (2*α*1^2)) hRow hCol χ hχ κ hκ
  change ‖M*torusHeatIntegralOperator t ht-torusHeatIntegralOperator t ht*M‖ ≤ _ at h
  rw [torusHeatIntegralOperator_eq_fourier,
    ← terminalSmoothing_eq_torusFourierHeat hα.le (pow_pos hr 2)] at h
  exact h.trans_eq (by simp only [one_pow,mul_one,div_one]; ring)

end FixedMass
