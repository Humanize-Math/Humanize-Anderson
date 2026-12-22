import Critical.SpectralBands
import Critical.Wegner
import Critical.Bernoulli

/-! §§5, 6, 15. Use the same projected eigenvectors in the trace and
conditional averaging. The exceptional set for small eigenvalues ranges
over a countable spectrum. No deterministic truncation of the Gaussian
or bound on the number of poles enters the averaging step. -/
noncomputable section
namespace Critical
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
set_option maxHeartbeats 800000

/-- F i x is one plus the expected damped trace at level i with mask x.
Only the absolute single-cell changes enter the budget. The number of
cells can vary with the level. -/
structure Interpolation (start cap : ℝ) where
  k : ℕ
  cells : ℕ → ℕ
  F : ∀ i, Cells.Mask (cells i) → ℝ
  A : ℕ → ℝ
  E : ℕ → ℝ
  M : ℝ
  initial : start ≤ F 0 (fun _ => false)
  finish : F k (fun _ => false) ≤ M
  nonnegative : 0 ≤ M
  total : 2 * (M + E 0) ≤ cap
  small : A 0 ≤ 1/2
  anti : Antitone A
  anti' : Antitone E
  pos : ∀ i, 0 ≤ A i
  pos' : ∀ i, 0 ≤ E i
  join : ∀ i < k, F i (fun _ => true) = F (i+1) (fun _ => false)
  insertion : ∀ i < k, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Cells.cost (F i) t ≤ (A i - A (i+1))*Cells.mean (F i) t + (E i - E (i+1))

theorem Interpolation.bound {start cap : ℝ} (p : Interpolation start cap) : start ≤ cap := by
  apply p.initial.trans
  apply le_trans _ p.total
  rcases Nat.eq_zero_or_pos p.k with hk | hk
  · have hh := p.finish
    rw [hk] at hh
    linarith only [hh,p.nonnegative,p.pos' 0]
  rw [← Cells.zero (p.F 0)]
  refine Insertion.trace_uniform p.k (fun i => Cells.mean (p.F i))
    (fun i => Cells.slope (p.F i)) p.A p.E p.nonnegative p.small p.anti p.anti'
    p.pos p.pos' ?_ ?_ (fun _ _ t _ => Cells.mean_derivative _ t) ?_
    0 hk 0 ⟨le_rfl,zero_le_one⟩
  · exact (Cells.zero (p.F p.k)).le.trans p.finish
  · intro i hi
    exact (Cells.one (p.F i)).trans ((p.join i hi).trans (Cells.zero (p.F (i+1))).symm)
  · intro i hi t ht
    exact (Cells.slope_bound _ ht).trans (p.insertion i hi t ht)

def normalProduct {Z : Type*} [MeasurableSpace Z] (p : ProbabilityMeasure Z) :
    ProbabilityMeasure (Z × ℝ) := ⟨(p : Measure Z).prod (gaussianReal 0 1), inferInstance⟩

/-- The unclipped operator is diagonal in a basis independent of the
constant Gaussian. The projection for the smoothed trace controls the
low spectrum by losing at most half the mass of each eigenvector. -/
structure Interpolated (Z : Type*) [MeasurableSpace Z] (ν : Law) (B ξ a N : ℝ) where
  p : ProbabilityMeasure Z
  X : Z × ℝ → Fourier
  measurable : Measurable X
  law : (normalProduct p : Measure (Z × ℝ)).map X = (ν : Measure Fourier)
  tr : Z × ℝ → ℝ
  clip : Set (Z × ℝ)
  C : ℝ
  g : ℝ
  β : ℝ
  pos : 0 ≤ C ∧ 0 ≤ β ∧ 0 < g ∧ g ≤ 1 ∧ 0 ≤ N ∧ 0 ≤ a
  small : 5*β+a ≤ ξ
  amplitude : g⁻¹ ≤ Real.exp (β*N)
  integrable : Integrable tr (normalProduct p : Measure (Z × ℝ))
  stages : Interpolation (∫ x, tr x ∂(normalProduct p : Measure (Z × ℝ))) (C*Real.exp (4*β*N))
  clipping : (normalProduct p : Measure (Z × ℝ)).real clip ≤ C * Real.exp (-a*N)
  t : ℕ → Z → ℝ
  W : ℕ → Z → ℝ
  mt : ∀ i, Measurable (t i)
  mw : ∀ i, Measurable (W i)
  weight : ∀ i z, W i z ∈ Set.Icc (0:ℝ) 1
  captures : ∀ x ∉ clip, ∀ i, |t i x.1 - g*x.2| ≤ Real.exp (6*N) → 1/2 ≤ W i x.1
  projects : ∀ x : Z × ℝ, ∀ J : Finset ℕ,
    ∑ i ∈ J, W i x.1 * (1+(t i x.1-g*x.2)^2)⁻¹ ≤ tr x
  count : ∀ x ∉ clip, ∀ u : ℝ, Real.exp (6*N) ≤ u → ∀ J : Finset ℕ,
    (∀ i ∈ J, |t i x.1-g*x.2| ≤ u) → (J.card:ℝ) ≤ C*u^2
  cols : ℝ → ℕ → Z → ℝ
  range : ∀ s : ℝ, 1 ≤ s → ∀ i z, cols s i z ∈ Set.Icc (0:ℝ) 1
  rank : ∀ s : ℝ, 1 ≤ s → ∀ z, ∀ J : Finset ℕ, ∑ i ∈ J, cols s i z ≤ C * Real.exp (4*s)
  expansion : ∀ x ∉ clip, (∀ i, t i x.1-g*x.2 ≠ 0) → ∀ s : ℝ, 1 ≤ s →
    Bands.hsNorm s (X x) ^ 2 ≤ ∑' i : ℕ, cols s i x.1 / (t i x.1-g*x.2)^2
  size : 4 + 3*C*Real.exp 2 + C ≤ B ∧ 3*C+2*Wegner.constant*C ≤ B

namespace Interpolated
variable {Z : Type*} [MeasurableSpace Z] {ν : Law} {B ξ a N : ℝ}
    (d : Interpolated Z ν B ξ a N)

def eigen (x : Z × ℝ) (i : ℕ) := d.t i x.1 - d.g*x.2

def near (n : ℕ) := {x : Z × ℝ | ∃ i ∈ Finset.range n, |d.eigen x i| ≤ Real.exp (-ξ*N)}

theorem tiny : Real.exp (-ξ*N) ≤ d.g := by
  obtain ⟨_,hb,hg,_,hN,ha⟩ := d.pos
  have he := d.small
  have hx : d.β ≤ ξ := by linarith
  have hh : d.g⁻¹ ≤ Real.exp (ξ*N) :=
    d.amplitude.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx hN))
  rw [neg_mul,Real.exp_neg]
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hg) hh

theorem low (x : Z × ℝ) (hx : x ∉ d.clip) (J : Finset ℕ)
    (hj : ∀ i ∈ J, |d.eigen x i| ≤ Real.exp (6*N)) :
    ∑ i ∈ J, (1+d.eigen x i ^ 2)⁻¹ ≤ 2*d.tr x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.projects x J) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (show 1 ≤ 2*d.W i x.1 by
    linarith only [d.captures x hx i (hj i hi)])

theorem wegner :
    (normalProduct d.p : Measure (Z × ℝ)).real (⋃ n, d.near n) ≤
      2*Wegner.constant*(Real.exp (-ξ*N)/d.g) *
        (∫ x, d.tr x ∂(normalProduct d.p : Measure (Z × ℝ))) +
        (normalProduct d.p : Measure (Z × ℝ)).real d.clip := by
  let μ : Measure (Z × ℝ) := normalProduct d.p
  have hm : Monotone d.near := by
    intro m n h x hx
    obtain ⟨i,hi,he⟩ := hx
    exact ⟨i,Finset.range_mono h hi,he⟩
  have hv := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hm)
  refine le_of_tendsto hv (Eventually.of_forall fun n => ?_)
  rw [mul_assoc (2:ℝ) Wegner.constant]
  refine Wegner.estimate (μ := (d.p : Measure Z)) d.pos.2.2.1 d.pos.2.2.2.1
    (Real.exp_pos _) d.tiny (Finset.range n) d.t d.W d.tr (d.near n) d.clip
    (fun i _ => d.mt i) (fun i _ => d.mw i) (fun i _ => d.weight i)
    d.integrable ?_ (fun x => d.projects x _)
  intro x hx hxc
  obtain ⟨i,hi,he⟩ := hx
  have hN := d.pos.2.2.2.2.1
  exact ⟨i,hi,d.captures x hxc i (he.trans (d.tiny.trans (d.pos.2.2.2.1.trans
    (Real.one_le_exp (by positivity))))),he⟩

def traceData : TraceData (Z × ℝ) ν B ξ a N where
  p := normalProduct d.p
  X := d.X
  measurable := d.measurable
  law := d.law
  tr := d.tr
  clip := d.clip
  near := ⋃ n, d.near n
  C := d.C
  W := 2*Wegner.constant
  g := d.g
  β := d.β
  pos := ⟨d.pos.1,mul_nonneg (by norm_num) Wegner.constant_pos.le,d.pos.2.1,d.pos.2.2.1⟩
  small := d.small
  amplitude := d.amplitude
  integrable := d.integrable
  nonneg := Eventually.of_forall fun x => by simpa using d.projects x ∅
  trace := d.stages.bound
  clipping := d.clipping
  wegner := d.wegner
  constants := d.size
  spectrum x hx hn := by
    have hu (i : ℕ) : Real.exp (-ξ*N) < |d.eigen x i| := by
      by_contra! hh
      exact hn (Set.mem_iUnion.mpr ⟨i+1,i,Finset.mem_range.mpr (Nat.lt_succ_self _),hh⟩)
    have hne (i : ℕ) : d.eigen x i ≠ 0 := abs_pos.mp ((Real.exp_pos _).trans (hu i))
    exact ⟨⟨d.eigen x,fun s i => d.cols s i x.1,fun s hs i => d.range s hs i _,
      fun s hs => d.rank s hs _,d.count x hx,d.low x hx,d.expansion x hx hne⟩,
      fun i => (hu i).le⟩
end Interpolated
end Critical
