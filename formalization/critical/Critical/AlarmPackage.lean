import Critical.AlarmScreen
import Critical.AlarmDiagonal

/-! Assembling the scalar MGF input. Finite initial indices do not
need geometric estimates, as the fixed-cutoff observations are bounded.
The small covariance error is derived from the integrated oscillation
of the tensor and the weighted two-point cumulant. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

def trivialBlocks {F : Z → ℝ} (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hf : Measurable F) (hb : ∀ z, |F z| ≤ c) (hm : (∫ z, F z ∂μ) = 0) : Blocks μ k F where
  n := 0
  l _ := 0
  X := fun _ _ => 0
  Y := fun _ _ _ => 0
  E := F
  sum := by ext; simp
  mx _ := measurable_const
  my _ _ := measurable_const
  me := hf
  ix := ProbabilityTheory.iIndepFun.of_subsingleton
  iy _ := ProbabilityTheory.iIndepFun.of_subsingleton
  B := 0
  d := c
  pos := ⟨le_rfl,hc⟩
  bx _ _ := by simp
  by' _ _ _ := by simp
  be := hb
  cx _ := by simp
  cy _ _ := by simp
  ce := hm

/-- Coarse weighted covariance and the scaled diagonal approximation,
with one sequence of deterministic error allowances. -/
structure Diagonal (μ : Measure Z) (V : ℕ → Z → UnitTorusOperator)
    (L : ℕ → ℝ) (ψ : ℕ → C(UnitTorus × UnitTorus, ℝ)) (v D : ℝ) where
  t : ℕ → ℝ
  ht : ∀ n, 0 < t n
  kernel : ∀ n, Kernel μ (V n) (ht n)
  r : ℕ → ℝ
  hr : ∀ n, 0 < r n
  p : ℕ
  A : ℝ
  H : ℝ
  pos : 0 ≤ A ∧ 0 ≤ H
  mass : Tendsto (fun n => L n * ProbabilityTheory.variance (Kernel.constant (V n)) μ) atTop (𝓝 v)
  test : Tendsto (fun n => Kernel.datum (ψ n)) atTop (𝓝 D)
  osc : ∀ᶠ n in atTop, ∀ z : Fin 3 → UnitTorus,
    (∫ x : UnitTorus, |anchoredCoarseCovarianceTest (ψ n) univ x z - ψ n (x,x)^2|) ≤
      (A/r n) * uvVertexDiameter (Fin.cons 0 z)
  weighted : ∀ᶠ n in atTop, (kernel n).weight (L n^(-20:ℝ)*r n) ≤
    H*(1+Real.log (L n))^p*(L n)^(-1:ℝ)

namespace Diagonal
variable {V : ℕ → Z → UnitTorusOperator} {L : ℕ → ℝ}
  {ψ : ℕ → C(UnitTorus × UnitTorus, ℝ)} {v D : ℝ} (a : Diagonal μ V L ψ v D)

def value (n : ℕ) := centeredKernelStatistic μ
  (physicalFullKernelCellPairing (a.ht n) (V n) (ψ n) univ)

omit [IsProbabilityMeasure μ] in
theorem measured (n : ℕ) : Measurable (a.value n) :=
  (measurable_physicalFullKernelCellPairing (a.ht n) (V n) (a.kernel n).meas (ψ n) univ).sub_const _

theorem centered (n : ℕ) : (∫ z, a.value n z ∂μ) = 0 := by
  let k := a.kernel n
  have hi := (integrable_and_exp_centered_physicalFullKernelCellPairing
    (a.ht n) (V n) k.meas (ψ n) (μ := μ) (B := k.b) (k.bound.mono fun _ hw x y => hw (x,y))).1
  unfold value centeredKernelStatistic
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]

omit [IsProbabilityMeasure μ] in
theorem bounded (n : ℕ) {B : ℝ} (hb : ∀ z, ‖V n z‖ ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z, |a.value n z| ≤ c := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  let Y := physicalFullKernelCellPairing (a.ht n) (V n) (ψ n) univ
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  obtain ⟨A,hA,hHeat⟩ := exists_norm_physicalHeatSmoothedKernel_le (a.ht n)
  let c := ‖ψ n‖*(A*|B|)
  refine ⟨c+|∫ z, Y z ∂μ|,by unfold c; positivity,fun z =>
    (abs_sub _ _).trans (add_le_add ?_ le_rfl)⟩
  change |Y z| ≤ c
  have h := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun q => ψ n q * (physicalHeatSmoothedKernel (a.ht n) (V n z) q).re)
    (C := c) (ae_of_all _ fun q => by
      rw [norm_mul,Real.norm_eq_abs ((physicalHeatSmoothedKernel (a.ht n) (V n z) q).re)]
      exact mul_le_mul ((ψ n).norm_coe_le_norm q) ((Complex.abs_re_le_norm _).trans
        ((hHeat (V n z) q).trans (mul_le_mul_of_nonneg_left ((hb z).trans (le_abs_self B)) hA)))
          (abs_nonneg _) (norm_nonneg _))
  simpa only [Y,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ,
    Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using h

theorem screened (hl : Tendsto L atTop atTop)
    (hb : ∀ n, ∃ B : ℝ, ∀ z, ‖V n z‖ ≤ B)
    {k : ℕ} (C : ℝ)
    (hc : ∀ᶠ n in atTop, ∃ b : Blocks μ k (a.value n),
      b.B ≤ C*(1+Real.log (L n))^a.p*L n^(-20:ℝ) ∧ b.d ≤ C*L n^(-20:ℝ) ∧
      max (ProbabilityTheory.variance b.strip μ) b.cost ≤
        C*(1+Real.log (L n))^a.p*L n^(-3:ℝ)) :
    Nonempty (Screened (fun _ => μ) a.value L v D) := by
  let Good (n : ℕ) (b : Blocks μ k (a.value n)) :=
    b.B ≤ C*(1+Real.log (L n))^a.p*L n^(-20:ℝ) ∧ b.d ≤ C*L n^(-20:ℝ) ∧
      max (ProbabilityTheory.variance b.strip μ) b.cost ≤ C*(1+Real.log (L n))^a.p*L n^(-3:ℝ)
  have he (n : ℕ) : ∃ b : Blocks μ k (a.value n), (∃ d, Good n d) → Good n b := by
    by_cases h : ∃ d, Good n d
    · obtain ⟨b,he⟩ := h
      exact ⟨b,fun _ => he⟩
    obtain ⟨B,hB⟩ := hb n
    obtain ⟨c,hc,h⟩ := a.bounded n hB
    exact ⟨trivialBlocks k hc (a.measured n) h (a.centered n),fun he => (‹¬ ∃ d, Good n d› he).elim⟩
  choose b h using he
  have hh : ∀ᶠ n in atTop, Good n (b n) := hc.mono h
  refine ⟨⟨k,a.p,C,C,b,fun n => Kernel.datum (ψ n),
    fun n => (ProbabilityTheory.variance (Kernel.constant (V n)) μ : ℂ),
    fun n => a.A*a.H*(1+Real.log (L n))^a.p*L n^(-21:ℝ),?_,a.test,
    (tendsto_coarse_scaled_diagonal_error _ _).comp hl,?_,hh.mono fun _ hr => hr.1,
    hh.mono fun _ hr => hr.2.1,hh.mono fun _ hr => hr.2.2⟩⟩
  · simpa only [Function.comp_def,Complex.ofReal_mul] using
      (Complex.continuous_ofReal.tendsto _).comp a.mass
  · filter_upwards [a.osc,a.weighted,hl.eventually_gt_atTop 0] with n hx hy hz
    exact (a.kernel n).price a.p hz (a.hr n) a.pos.1 (ψ n) hx hy

end Diagonal
end Critical.Shield.Alarm

