import PaperAlignment.ShapeSweepTestNet
import Critical.ResetBudget

/-! A single finite collection of smooth cylindrical tests on a compact
piece. The approximation error is paid at the ends of the piece, and
the local estimates on its interior are proportional to the time step. -/
noncomputable section
namespace Critical.Shape.Sweep
open PAM4D FixedMass MeasureTheory Filter Topology Set RealAxis
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

variable {X : Type*} [MetricSpace X] {K : Set X} {ρ : X → Law}
    {N C r δ e : ℝ}

variable {O : X → (Fourier → ℝ) → ℝ}

structure TestTable (K : Set X) (ρ : X → Law) (O : X → (Fourier → ℝ) → ℝ) (N e : ℝ) where
  I : Type
  finite : Finite I
  test : I → Fourier → ℝ
  smooth : ∀ i, Controlled N (test i)
  index : BLFunction → I
  error : ∀ f : BLFunction, ∀ x ∈ K,
    |value f (ρ x) - O x (test (index f))| ≤ e

namespace TestTable
omit [MetricSpace X]
variable (a : TestTable K ρ O N e)

open Classical in
def observe (x : X) (f : Fourier → ℝ) :=
  if hf : Paper.BL.Test f then O x (a.test (a.index ⟨f,hf⟩)) else 0

theorem accurate (x : X) (hx : x ∈ K) (f : Fourier → ℝ) (hf : Paper.BL.Test f) :
    |(∫ y, f y ∂(ρ x : Measure Fourier)) - a.observe x f| ≤ e := by
  rw [observe,dif_pos hf]
  exact a.error ⟨f,hf⟩ _ hx

theorem eventually_test {ι : Type*} {l : Filter ι} {x y : ι → X} {s : ι → ℝ}
    (h : ∀ f, Controlled N f → ∀ᶠ i in l, |O (x i) f - O (y i) f| ≤ e*s i) :
    ∀ᶠ i in l, ∀ f, Paper.BL.Test f → |a.observe (x i) f - a.observe (y i) f| ≤ e*s i := by
  letI := a.finite
  filter_upwards [eventually_all.mpr (fun k => h _ (a.smooth k))] with i hi f hf
  rw [observe,observe,dif_pos hf,dif_pos hf]
  exact hi _

end TestTable

def testCost (N C r : ℝ) :=
  (66*kernelCost+4*C + (testModes.constant+2))*Real.exp (-5*r*N)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {V : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

theorem anchor_cost (a : RealAxis.Anchor φ V) (hs : a.sized N C r)
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hr : 20*r ≤ 1) (f : BLFunction) {g : Fourier → ℝ}
    (hg : Controlled N g)
    (ha : ∀ z, |f.val (Cylindrical.project (testModes N) z) - g z| ≤ 2*Real.exp (-10*N)) :
    |value f a.law - a.average g| ≤ testCost N C r := by
  have hl := mul_le_mul_of_nonneg_right hr (zero_le_one.trans hN)
  have hk : 0 ≤ kernelCost := kernel16_bounds.choose_spec.1
  have ht : 0 ≤ testModes.constant := torusOperatorKernelH5_norm_le.choose_spec.1
  have h₁ : a.back.error ≤ (66*kernelCost+4*C)*Real.exp (-5*r*N) := by
    change (66*kernelCost+4*a.D)*Real.exp (-(a.ξ*a.N)/2) ≤ _
    exact mul_le_mul (by linarith only [hs.1]) (Real.exp_le_exp.mpr (by linarith only [hs.2.1]))
      (Real.exp_pos _).le (by positivity)
  have h₂ : approximationCost N (a.ξ*a.N) ≤ (testModes.constant+2)*Real.exp (-5*r*N) := by
    rw [approximationCost,add_mul,mul_left_comm,← Real.exp_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [hs.2.2,hl,hN])) ht) (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hl,hN])) (by norm_num))
  rw [testCost,add_mul]
  exact (abs_sub_le _ (a.average f.val) _).trans (add_le_add
    ((a.back.comparison _ f.property.cont f.property.1 f.property.2).trans h₁)
    ((projection_error a.observation f.property.cont f.property.1 f.property.2 hg ha).trans h₂))

theorem table_exists (hK : IsCompact K) (hρ : ContinuousOn ρ K)
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hr : 20*r ≤ 1) (he : testCost N C r < e)
    {ψ : X → UnitTorusMollifier}
    (ha : ∀ x ∈ K, ∃ a : RealAxis.Anchor (ψ x) V, a.law = ρ x ∧ a.sized N C r ∧
      ∀ f, Controlled N f → a.average f = O x f) :
    Nonempty (TestTable K ρ O N e) := by
  obtain ⟨I,hI,g,hg⟩ := test_net hK hρ (sub_pos.mpr he)
  choose index hi using hg
  choose test hs ht using fun i => controlled_test hN (g i).val (g i).property.1 (g i).property.2
  refine ⟨⟨I,hI,test,hs,index,?_⟩⟩
  intro f x hx
  obtain ⟨a,h₁,h₂,h₃⟩ := ha x hx
  have hc := anchor_cost a h₂ hN hC hr (g (index f)) (hs _) (ht _)
  rw [h₁,h₃ _ (hs _)] at hc
  exact (abs_sub_le _ _ _).trans ((add_le_add (hi f x hx) hc).trans_eq (sub_add_cancel _ _))

end Critical.Shape.Sweep
