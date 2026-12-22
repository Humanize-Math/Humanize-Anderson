import Critical.Corollary
import Critical.Reality
import FixedMass.DistributionNativeTopology

/-! Passage from the matrix coordinates (k,l) to real cosine/sine test pairs.
The sign in the first coefficient is conjugated, as in the sesquilinear
inner product. We compare to the native operator distribution on all bounded
operators, and retain every matrix entry on real symmetric kernels. -/
noncomputable section
namespace Critical.Native
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

abbrev Index := RealTorusMode × RealTorusMode

def pos (b : Bool) : ℂ := if b then ((-(1/2) : ℝ) : ℂ) * Complex.I else ((1/2 : ℝ) : ℂ)
def neg (b : Bool) : ℂ := if b then -pos b else pos b

theorem mode (i : RealTorusMode) :
    complexRealTorusMode i = pos i.2 • torusOperatorMode 1 i.1 +
      neg i.2 • torusOperatorMode 1 (-i.1) := by
  rcases i with ⟨k, b⟩
  cases b
  · rw [complexRealTorusMode_cos, smul_add]
    rfl
  · rw [complexRealTorusMode_sin, smul_sub, sub_eq_add_neg, ← neg_smul]
    rfl

def entry (x : Fourier) (i j : RealTorusMode) : ℂ :=
  conj (pos i.2) * (pos j.2 * raw x (i.1,j.1) + neg j.2 * raw x (i.1,-j.1)) +
  conj (neg i.2) * (pos j.2 * raw x (-i.1,j.1) + neg j.2 * raw x (-i.1,-j.1))

def coords (x : Fourier) (p : Index) : ℝ :=
  ((entry x p.1 p.2).re + (entry x p.2 p.1).re) / 2

theorem raw_kernel (A : UnitTorusOperator) (k l : Grid 4) :
    raw (kernel16 A) (k,l) = ⟪torusOperatorMode 1 k, A (torusOperatorMode 1 l)⟫_ℂ := by
  rw [raw, kernel16_apply, mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne')]
  rfl

theorem entry_kernel (A : UnitTorusOperator) (i j : RealTorusMode) :
    entry (kernel16 A) i j = ⟪complexRealTorusMode i, A (complexRealTorusMode j)⟫_ℂ := by
  rw [mode i, mode j]
  simp only [entry, raw_kernel, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  ring

theorem coords_kernel (A : UnitTorusOperator) (p : Index) :
    coords (kernel16 A) p = unitTorusOperatorPair A p.1 p.2 := by
  rw [coords, entry_kernel, entry_kernel, unitTorusOperatorPair]

theorem entry_cont (i j : RealTorusMode) : Continuous (fun x => entry x i j) := by
  unfold entry
  exact (continuous_const.mul ((continuous_const.mul (raw_continuous _)).add
    (continuous_const.mul (raw_continuous _)))).add
    (continuous_const.mul ((continuous_const.mul (raw_continuous _)).add
      (continuous_const.mul (raw_continuous _))))

theorem coords_cont : Continuous coords := by
  apply continuous_pi
  intro p
  exact ((Complex.continuous_re.comp (entry_cont p.1 p.2)).add
    (Complex.continuous_re.comp (entry_cont p.2 p.1))).div_const 2

private theorem energy_le (k l : Grid 4) (b c : Bool) :
    energy (k,l) ≤ unitTorusKernelWeight ((k,b),(l,c)) := by
  have hn (z : Grid 4) : 0 ≤ frequency z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change 1 + frequency k + frequency l ≤ (1 + frequency k) * (1 + frequency l)
  nlinarith only [mul_nonneg (hn k) (hn l)]

private theorem norm_pos (b : Bool) : ‖pos b‖ = 1/2 := by
  cases b <;> norm_num [pos,norm_mul]

private theorem norm_neg (b : Bool) : ‖neg b‖ = 1/2 := by
  cases b <;> simp [neg,norm_pos]

private theorem two (b : Bool) {u v : ℂ} {R : ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖pos b * u + neg b * v‖ ≤ R := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pos, norm_neg]
  linarith

theorem entry_bound (x : Fourier) (i j : RealTorusMode) :
    ‖entry x i j‖ ≤ ‖x‖ * unitTorusKernelWeight (i,j) ^ 8 := by
  have he := energy_le i.1 j.1 i.2 j.2
  have h (k l : Grid 4) (hk : k = i.1 ∨ k = -i.1) (hl : l = j.1 ∨ l = -j.1) :
      ‖raw x (k,l)‖ ≤ ‖x‖ * unitTorusKernelWeight (i,j) ^ 8 := by
    refine (KernelDistribution.raw_bound x _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (energy_ge _)) ?_ _) (norm_nonneg _))
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
      simpa only [energy,frequency,gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sq] using he
  unfold entry
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_pos, norm_neg]
  have h₁ := two j.2 (h _ _ (.inl rfl) (.inl rfl)) (h _ _ (.inl rfl) (.inr rfl))
  have h₂ := two j.2 (h _ _ (.inr rfl) (.inl rfl)) (h _ _ (.inr rfl) (.inr rfl))
  linarith only [h₁,h₂]

theorem coords_box {x : Fourier} {N : ℕ} (h : ‖x‖ < (N:ℝ)) :
    coords x ∈ distributionCoefficientBox unitTorusKernelWeight (8,N) := by
  rintro ⟨i,j⟩ _
  have h₁ := (Complex.abs_re_le_norm _).trans (entry_bound x i j)
  have h₂ := (Complex.abs_re_le_norm _).trans (entry_bound x j i)
  rw [show unitTorusKernelWeight (j,i) = unitTorusKernelWeight (i,j) from mul_comm _ _] at h₂
  apply abs_le.mp
  rw [coords, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.le (show 0 ≤ unitTorusKernelWeight (i,j)^8 by positivity))
  linarith only [h₁,h₂,abs_add_le (entry x i j).re (entry x j i).re]

def split (x : Fourier) : UnitTorusKernelDistribution :=
  ⟨coords x, by
    obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
    exact ⟨(8,N),coords_box hN⟩⟩

theorem split_kernel (A : UnitTorusOperator) :
    split (kernel16 A) = (unitTorusOperatorDistribution A).1 :=
  FourierDistribution.ext (coords_kernel A)

theorem split_cont : Continuous split := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  let s : Set Fourier := {y | ‖y‖ < (N:ℝ)}
  have hs : s ∈ 𝓝 x := continuous_norm.continuousAt.eventually (gt_mem_nhds hN)
  suffices ContinuousOn split s from this.continuousAt hs
  rw [continuousOn_iff_continuous_restrict]
  let b : s → distributionCoefficientBox unitTorusKernelWeight (8,N) :=
    fun y => ⟨coords y.val, coords_box y.property⟩
  have hb : Continuous b := (coords_cont.comp continuous_subtype_val).subtype_mk _
  exact (FourierDistribution.continuous_ofBox _).comp hb

abbrev Space := UnitTorusNativeKernelTestSpace →L[ℝ] ℝ
scoped instance nativeMeasurable : MeasurableSpace Space := borel _
scoped instance nativeBorel : BorelSpace Space := ⟨rfl⟩

def embed (x : Fourier) : Space := unitTorusNativeStrongKernel (split x)

theorem embed_cont : Continuous embed := continuous_unitTorusNativeStrongKernel.comp split_cont

theorem embed_kernel (A : UnitTorusOperator) :
    embed (kernel16 A) = unitTorusNativeStrongKernel (unitTorusOperatorDistribution A).1 := by
  rw [embed,split_kernel]

end Critical.Native
