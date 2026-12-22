import Critical.Assembly
import Critical.Readout

/-!
# A mass observable obtained from finite damped inverses

This file separates the finite-operator input (screened inverses and
extrapolation at one cutoff) from the bounded Lipschitz observable of a
law. The kernel enters the observable only through the heat sandwich.
-/

noncomputable section
namespace Critical.Readout
open Filter Topology MeasureTheory Finset FixedMass PAM4D
open scoped InnerProductSpace NNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- One set of deterministic coefficients, common to every law being
compared at the given observation index. b is βN and m is z d⁻².
The input X includes symmetrization of the real kernel. -/
structure Data where
  n : ℕ
  b : ℝ
  r : ℝ
  K : ℝ
  m : ℝ
  mpos : 0 < m
  e : UnitTorusL2
  unit : ‖e‖ = 1
  P : Operator
  Pself : ∀ v, ⟪e,P v⟫_ℂ = ⟪P e,v⟫_ℂ
  heat : P e = (Real.exp (-(r^2)/2) : ℂ) • e
  D₀ : Operator
  realD : ∀ u, (⟪D₀ u,u⟫_ℂ).im = 0
  X : Fourier → Operator
  realX : ∀ x u, (⟪X x u,u⟫_ℂ).im = 0
  C : ℝ
  Cpos : 0 ≤ C
  smooth : ∀ x y, ‖X x-X y‖ ≤ C * dist x y

namespace Data
variable (p : Data)

def W (j : ℕ) : Operator := p.D₀ - (((j:ℝ)*p.m : ℝ) : ℂ) • (Complex.I • (1:Operator))
def D (j : ℕ) : Operator := Ring.inverse (p.W j)
def M : ℝ := ‖p.D₀‖ + ((p.n : ℝ)+1)*p.m
def A : ℝ := p.m⁻¹
def B : ℝ := p.M^2/p.m

theorem Mpos : 0 < p.M := by
  have := p.mpos
  unfold M
  positivity

theorem W_norm (j : ℕ) (hj : j ∈ range p.n) : ‖p.W (j+1)‖ ≤ p.M := by
  have h := p.mpos
  have hn : (j:ℝ)+1 ≤ (p.n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (mem_range.mp hj).le
  unfold W M
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  have hI : ‖Complex.I • (1:Operator)‖ ≤ 1 := by
    refine (norm_smul_le Complex.I (1:Operator)).trans ?_
    rw [Complex.norm_I, one_mul]
    exact ContinuousLinearMap.norm_id_le
  refine (norm_smul_le ((((j+1:ℕ):ℝ)*p.m : ℝ) : ℂ) (Complex.I • (1:Operator))).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hI).trans ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right hn h.le

theorem W_im (j : ℕ) (u : UnitTorusL2) :
    ‖u‖^2 * p.m ≤ (⟪p.W (j+1) u,u⟫_ℂ).im := by
  rw [W, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_sub_left,
    inner_smul_left, inner_smul_left, Complex.sub_im, p.realD,
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).trans (Complex.ofReal_pow _ _).symm]
  simp only [Complex.conj_ofReal, Complex.conj_I, Complex.mul_im, Complex.neg_im,
    Complex.neg_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Nat.cast_add, Nat.cast_one, show algebraMap ℝ ℝ ‖u‖ = ‖u‖ by rfl]
  nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) p.mpos.le)
    (sq_nonneg ‖u‖)]

theorem nodes {T : Operator} (hT : ∀ u, (⟪T u,u⟫_ℂ).im = 0) :
    GoodNodes p.n p.D p.A p.B T :=
  nodes_of_imaginary p.mpos p.Mpos p.W_norm (fun j _ => p.W_im j) hT

theorem W_unit (j : ℕ) (hj : j ∈ range p.n) : IsUnit (p.W (j+1)) :=
  (inverse_pair p.mpos p.Mpos (p.W_norm j hj) (p.W_im j) (p.realX 0)).1

def read (x : Fourier) : ℝ := J p.n p.b p.K p.r p.e p.D (p.X x)
def sampleBound := Real.exp (p.r^2) * (p.A+p.A^2*p.B)
def sampleLip := Real.exp (p.r^2) * (p.A^2*p.B^2)
def supBound := gain p.b p.K * (weightSum p.n * p.sampleBound + |p.K|)
def lipBound := gain p.b p.K * weightSum p.n * p.sampleLip * p.C

theorem sample_bound (j : ℕ) (hj : j ∈ range p.n) (x : Fourier) :
    |sample p.r p.e (p.D (j+1)) (p.X x)| ≤ p.sampleBound := by
  have h := p.nodes (p.realX x)
  rw [sample, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((entry_le p.unit _).trans
    (wood_bound (h.bound j hj) (h.inverse j hj))) (Real.exp_pos _).le

theorem sample_lip (j : ℕ) (hj : j ∈ range p.n) (x : Fourier) {Y : Operator}
    (hy : ∀ u, (⟪Y u,u⟫_ℂ).im = 0) :
    |sample p.r p.e (p.D (j+1)) (p.X x) - sample p.r p.e (p.D (j+1)) Y| ≤
      p.sampleLip * ‖p.X x - Y‖ := by
  have h := p.nodes (p.realX x)
  have h' := p.nodes hy
  rw [sample, sample, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), entry_diff,
    sampleLip, mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_left ((entry_le p.unit _).trans
    (wood_lipschitz (h.bound j hj) (h.unit j hj) (h'.unit j hj)
      (h.inverse j hj) (h'.inverse j hj))) (Real.exp_pos _).le

theorem read_bound (x : Fourier) : |p.read x| ≤ p.supBound :=
  J_bound _ _ _ p.unit (p.nodes (p.realX x))

theorem read_lip (x y : Fourier) : |p.read x-p.read y| ≤ p.lipBound * dist x y := by
  have hw : 0 ≤ weightSum p.n := sum_nonneg fun _ _ => abs_nonneg _
  have hg : 0 ≤ gain p.b p.K := abs_nonneg _
  refine (J_lipschitz p.b p.K p.r p.unit (p.nodes (p.realX x)) (p.nodes (p.realX y))).trans ?_
  refine (mul_le_mul_of_nonneg_left (p.smooth x y) (by positivity :
    0 ≤ gain p.b p.K * weightSum p.n * Real.exp (p.r^2) * p.A^2 * p.B^2)).trans_eq ?_
  unfold lipBound sampleLip
  ring

theorem sample_cont (j : ℕ) (hj : j ∈ range p.n) :
    Continuous (fun x => sample p.r p.e (p.D (j+1)) (p.X x)) := by
  have hp : 0 ≤ p.sampleLip := by unfold sampleLip; positivity
  apply LipschitzWith.continuous (K := ⟨p.sampleLip*p.C, mul_nonneg hp p.Cpos⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact (p.sample_lip j hj x (p.realX y)).trans
    ((mul_le_mul_of_nonneg_left (p.smooth x y) hp).trans_eq (mul_assoc _ _ _).symm)

end Data

/-! The two dampings in §14. All the entries and operator bounds below
are in the original physical units. Only positive pairs (j,k) need an
estimate comparing the two endpoints. -/

def interpolationCost (n : ℕ) (H : Operator) (M : ℝ) :=
  (n.factorial:ℝ)*M*(‖H‖*M)^n

/-- Inverses on a line of equally spaced nodes. Only the scalar
matrix entries need to be measurable. -/
structure DampedLine {Ω : Type*} [MeasurableSpace Ω] (p : Data)
    (H : Operator) (M : ℝ) (Z : ℕ → Ω → Operator) : Prop where
  measurable : ∀ j ≤ p.n, Measurable (fun ω => entry p.e (Z j ω))
  bound : ∀ j ≤ p.n, ∀ ω, ‖Z j ω‖ ≤ M
  inverses : ∀ ω, ∃ T : ℕ → Hamiltonian,
    (∀ j ≤ p.n, IsDomainInverse (T j) (Z j ω)) ∧
    ∀ j < p.n, ∀ u, T (j+1) u = T j u + H (u : UnitTorusL2)

theorem entry_extrapolate (e : UnitTorusL2) (n : ℕ) (Z : ℕ → Operator) :
    entry e (extrapolate n Z) = extrapolate n (fun j => entry e (Z j)) := by
  simp only [entry, extrapolate, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right_eq_smul,
    Complex.re_sum, Complex.smul_re]

/-- Integrate the operator interpolation error without taking any
operator-valued expectations. -/
theorem DampedLine.expected {Ω : Type*} [MeasurableSpace Ω] {p : Data}
    {H : Operator} {M : ℝ} {Z : ℕ → Ω → Operator}
    (l : DampedLine p H M Z) (ν : ProbabilityMeasure Ω) :
    |extrapolate p.n (fun j => ∫ ω, entry p.e (Z j ω) ∂(ν : Measure Ω)) -
      ∫ ω, entry p.e (Z 0 ω) ∂(ν : Measure Ω)| ≤ interpolationCost p.n H M := by
  have hi (j : ℕ) (hj : j ≤ p.n) :
      Integrable (fun ω => entry p.e (Z j ω)) (ν : Measure Ω) :=
    (integrable_const M).mono' (l.measurable j hj).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact (entry_le p.unit _).trans (l.bound j hj ω))
  let F (j : ℕ) (ω : Ω) := omega p.n (j+1)*entry p.e (Z (j+1) ω)
  have hf (j : ℕ) (hj : j ∈ range p.n) : Integrable (F j) (ν : Measure Ω) :=
    (hi (j+1) (mem_range.mp hj)).const_mul _
  have hex : extrapolate p.n (fun j => ∫ ω, entry p.e (Z j ω) ∂(ν : Measure Ω)) =
      ∫ ω, ∑ j ∈ range p.n, F j ω ∂(ν : Measure Ω) := by
    rw [integral_finset_sum _ hf]
    simp only [F, extrapolate, integral_const_mul, smul_eq_mul]
  rw [hex, ← integral_sub (integrable_finset_sum _ hf) (hi 0 (Nat.zero_le _)),
    ← Real.norm_eq_abs]
  have hp (ω : Ω) : ‖(∑ j ∈ range p.n, F j ω) - entry p.e (Z 0 ω)‖ ≤
      interpolationCost p.n H M := by
    obtain ⟨T,ht,hs⟩ := l.inverses ω
    change ‖extrapolate p.n (fun j => entry p.e (Z j ω)) - entry p.e (Z 0 ω)‖ ≤ _
    rw [Real.norm_eq_abs, ← entry_extrapolate, entry_diff]
    exact (entry_le p.unit _).trans (inverse_interpolation
      (Z := fun j => Z j ω) ht hs le_rfl (fun j hj => l.bound j hj ω))
  simpa using norm_integral_le_of_norm_le_const
    (μ := (ν : Measure Ω)) (.of_forall hp)

/-- Scalar damping of size z² d⁻² and localized damping of size z d⁻². -/
def scalarStep (h : ℝ) : Operator := -((h : ℂ) • (Complex.I • (1:Operator)))
def localStep (p : Data) : Operator := p.P * scalarStep p.m * p.P

/-- The two endpoints need not be coupled. The j direction removes the
localized damping only at d, where the undamped inverse is bounded. -/
structure DampedPair {Ω : Type*} [MeasurableSpace Ω] (p : Data)
    (ν : ProbabilityMeasure Ω) (Z : ℕ → Ω → Operator) (a : ℝ) where
  ρ : ProbabilityMeasure Ω
  left : ℕ → ℕ → Ω → Operator
  right : ℕ → ℕ → Ω → Operator
  left_zero : ∀ j, left j 0 = Z j
  right_zero : a = (p.K⁻¹)^2 *
    ((∫ ω, entry p.e (right 0 0 ω) ∂(ρ : Measure Ω)) - p.K)
  h : ℝ
  hpos : 0 < h
  auxBound : ℝ
  finalBound : ℝ
  left_aux : ∀ j ∈ range p.n, DampedLine p (scalarStep h) auxBound (left (j+1))
  right_aux : ∀ j ∈ range p.n, DampedLine p (scalarStep h) auxBound (right (j+1))
  final : DampedLine p (localStep p) finalBound (fun j => right j 0)
  τ : ℝ
  compare : ∀ j ∈ range p.n, ∀ k ∈ range p.n,
    |(∫ ω, entry p.e (left (j+1) (k+1) ω) ∂(ν : Measure Ω)) -
      ∫ ω, entry p.e (right (j+1) (k+1) ω) ∂(ρ : Measure Ω)| ≤ τ

variable {Ω : Type*} [MeasurableSpace Ω] {p : Data} {μ : Law} {record err : ℝ}

def DampedPair.error {ν : ProbabilityMeasure Ω} {Z : ℕ → Ω → Operator} {a : ℝ}
    (q : DampedPair p ν Z a) :=
  let u := interpolationCost p.n (scalarStep q.h) q.auxBound
  (p.K⁻¹)^2 * (weightSum p.n * (u + weightSum p.n * q.τ + u) +
    interpolationCost p.n (localStep p) q.finalBound)

/-- A coupling of the real law and the screened comparison at one
cutoff. The local estimates apply on this probability space alone. -/
structure Evaluation (Ω : Type*) [MeasurableSpace Ω] (p : Data)
    (μ : Law) (record err : ℝ) where
  ν : ProbabilityMeasure Ω
  kernel : Ω → Fourier
  measurable : Measurable kernel
  law : (ν : Measure Ω).map kernel = (μ : Measure Fourier)
  screened : Ω → Hamiltonian
  damped : ℕ → Ω → Hamiltonian
  Z : ℕ → Ω → Operator
  perturb : ∀ j ∈ range p.n, ∀ ω u,
    damped (j+1) ω u = screened ω u + (p.P*p.W (j+1)*p.P) (u : UnitTorusL2)
  inverse : ∀ j ∈ range p.n, ∀ ω, IsDomainInverse (damped (j+1) ω) (Z (j+1) ω)
  entry_meas : ∀ j ∈ range p.n, Measurable (fun ω => entry p.e (Z (j+1) ω))
  V : ℝ
  Z_bound : ∀ j ∈ range p.n, ∀ ω, ‖Z (j+1) ω‖ ≤ V
  bad : Set Ω
  bad_meas : MeasurableSet bad
  δ : ℝ
  δpos : 0 ≤ δ
  good : ∀ ω ∉ bad, ∃ R, IsDomainInverse (screened ω) R ∧
    (∀ u, (⟪(p.P*R*p.P) u,u⟫_ℂ).im = 0) ∧ ‖p.X (kernel ω) - p.P*R*p.P‖ ≤ δ
  a : ℝ
  normalization : record = -(p.b^(1/4:ℝ))*a
  pair : DampedPair p ν Z a
  budget : gain p.b p.K * (weightSum p.n *
    (p.sampleLip * δ + (ν : Measure Ω).real bad * (p.sampleBound + V))) +
      |-(p.b^(1/4:ℝ))| * pair.error ≤ err

/-- Lemma highprec after the comparison at strictly positive damping
nodes. The factor K⁻² is applied once, after both extrapolations. -/
theorem Evaluation.mpbound (q : Evaluation Ω p μ record err) :
    |(p.K⁻¹)^2 *
      (extrapolate p.n (fun j => ∫ ω, entry p.e (q.Z j ω) ∂(q.ν : Measure Ω)) -
        p.K) - q.a| ≤ q.pair.error := by
  let A (j k : ℕ) := ∫ ω, entry p.e (q.pair.left j k ω) ∂(q.ν : Measure Ω)
  let B (j k : ℕ) := ∫ ω, entry p.e (q.pair.right j k ω) ∂(q.pair.ρ : Measure Ω)
  have h := double_extrapolation (A := A) (B := B) (n := p.n)
    (fun j hj => (abs_sub_comm _ _).trans_le ((q.pair.left_aux j hj).expected q.ν))
    (fun j hj => (abs_sub_comm _ _).trans_le ((q.pair.right_aux j hj).expected q.pair.ρ))
    q.pair.compare (q.pair.final.expected q.pair.ρ)
  have ha (j : ℕ) : A j 0 = ∫ ω, entry p.e (q.Z j ω) ∂(q.ν : Measure Ω) := by
    simp only [A, q.pair.left_zero]
  simp_rw [ha] at h
  conv_lhs => rw [q.pair.right_zero]
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem Data.continuous (p : Data) : Continuous p.read := by
  have hp : 0 ≤ p.lipBound := by
    have hw : 0 ≤ weightSum p.n := sum_nonneg fun _ _ => abs_nonneg _
    have := p.Cpos
    unfold Data.lipBound gain Data.sampleLip
    positivity
  exact LipschitzWith.continuous (K := ⟨p.lipBound,hp⟩)
    (LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq]; exact p.read_lip x y)

theorem Evaluation.accuracy (q : Evaluation Ω p μ record err) :
    |(∫ x, p.read x ∂(μ : Measure Fourier)) - record| ≤ err := by
  rw [← q.law, integral_map q.measurable.aemeasurable p.continuous.measurable.aestronglyMeasurable]
  conv_lhs => arg 1; rhs; rw [q.normalization]
  have hm : 0 ≤ p.sampleLip := by unfold Data.sampleLip; positivity
  refine le_trans (critread (X := fun ω => p.X (q.kernel ω))
    (G := fun j ω => entry p.e (q.Z j ω)) (e := p.e) (D := p.D)
    (r := p.r) (b := p.b) ?_ ?_ q.bad_meas (mul_nonneg hm q.δpos) ?_ ?_ q.mpbound) q.budget
  · intro j hj
    exact (integrable_const p.sampleBound).mono'
      (((p.sample_cont j hj).measurable.comp q.measurable).aestronglyMeasurable)
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact p.sample_bound j hj _)
  · intro j hj
    exact (integrable_const q.V).mono' (q.entry_meas j hj).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact (entry_le p.unit _).trans (q.Z_bound j hj _))
  · intro j hj ω hω
    obtain ⟨R,hR,hr,hclose⟩ := q.good ω hω
    have hs := sample_on_inverse p.r hR (q.inverse j hj ω) (q.perturb j hj ω)
      (Ring.mul_inverse_cancel _ (p.W_unit j hj)) (Ring.inverse_mul_cancel _ (p.W_unit j hj))
      ((p.nodes hr).unit j hj) p.Pself p.heat
    dsimp only
    rw [← hs]
    exact (p.sample_lip j hj _ hr).trans (mul_le_mul_of_nonneg_left hclose hm)
  · intro j hj ω _
    exact (abs_sub _ _).trans (add_le_add (p.sample_bound j hj _)
      ((entry_le p.unit _).trans (q.Z_bound j hj _)))

variable {K X : Type*} [TopologicalSpace K] [MetricSpace X]

/-- At sufficiently large indices use the explicit readout. The zero
extension below the first useful scale does not affect its accuracy. -/
def observable (Ω : Type*) [MeasurableSpace Ω] (e : X ≃ₜ Law)
    (S : Scheme Cutoff K X) (c : ℝ) (P : ℕ → Data)
    (hs : ∀ᶠ j in atTop, (P j).supBound ≤ Real.exp (c*scale j/2) ∧
      (P j).lipBound ≤ Real.exp (c*scale j/2))
    (ha : ∃ b H : ℝ, 0 < b ∧ 0 ≤ H ∧
      ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
        Tendsto i atTop S.cutoff → Tendsto a atTop (𝓝 m) →
        ∀ᶠ j in atTop, ∀ᶠ n in atTop,
          Nonempty (Evaluation Ω (P j) (e (S.coarse j (S.data (i n) (a n) j)))
            (S.mass j (S.data (i n) (a n) j)) (H*Real.exp (-b*scale j)))) :
    MassObservable e S c := by
  let j₀ := (eventually_atTop.mp hs).choose
  have hj₀ := (eventually_atTop.mp hs).choose_spec
  refine ⟨fun j => if j₀ ≤ j then (P j).read else fun _ => 0, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split
    · exact (P j).continuous
    · exact continuous_const
  · intro j x
    dsimp only
    split
    · rename_i hj
      exact ((P j).read_bound x).trans (hj₀ j hj).1
    · rw [abs_zero]; exact (Real.exp_pos _).le
  · intro j x y
    dsimp only
    split
    · rename_i hj
      exact ((P j).read_lip x y).trans
        (mul_le_mul_of_nonneg_right (hj₀ j hj).2 dist_nonneg)
    · rw [sub_self, abs_zero]; positivity
  · obtain ⟨b,H,hb,hH,h⟩ := ha
    refine ⟨b,H,hb,hH,?_⟩
    intro i a m hi hm
    filter_upwards [eventually_ge_atTop j₀, h i a m hi hm] with j hj hv
    simp only [if_pos hj]
    filter_upwards [hv] with n hn
    obtain ⟨q⟩ := hn
    exact q.accuracy

end Critical.Readout
