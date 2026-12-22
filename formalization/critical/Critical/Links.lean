import Critical.BLDistance
import Critical.HeatReturn
import Critical.Uniqueness
import Critical.RealPart
import Critical.NuclearPath
import Critical.ShiftGap
import Critical.Projected

/-! Single-interval law comparison. At each change of anchor return
to the same real law on the two sides. Sum the scalar BL errors before
converting to the probability metric. The auxiliary probability spaces
of the endpoint comparisons are allowed to be different. -/
noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000

def kernelCost : ℝ := kernel16_bounds.choose

structure Good (z : Sample) (s t : ℝ) : Prop where
  dampA : IsDomainInverse (damp z.A (Complex.I * (Real.exp (-5*t) : ℂ))) z.DA
  dampB : IsDomainInverse (damp z.B (Complex.I * (Real.exp (-5*t) : ℂ))) z.DB
  dampH : IsDomainInverse (damp z.H (Complex.I * (Real.exp (-5*t) : ℂ))) z.DH
  data : Nonempty (HeatData z s)

theorem Good.regular {z : Sample} {s t : ℝ} (h : Good z s t)
    (gap : ‖z.DA‖ ≤ Real.exp t) :
    Regular z (Complex.I * (Real.exp (-5*t) : ℂ)) (Real.exp (-s)^2)
      (Real.exp t) kernelCost kernel16 := by
  obtain ⟨b,hb,he⟩ := h.data.some.symbol
  exact ⟨h.dampA,h.dampB,h.dampH,gap,h.data.some.short,h.data.some.contract,h.data.some.heat,
    kernel16_bounds.choose_spec.2.2 z.P b _ (sq_nonneg _) hb he⟩

/-- The excluded event and the insertion cost use a common residual
basis and the same trace chain. The initial operator on the exceptional
event may be the clipped version. -/
structure Return (μ : Law) where
  Z : Type
  [space : MeasurableSpace Z]
  N : ℝ
  ξ : ℝ
  a : ℝ
  D : ℝ
  s : ℝ
  spec : Projected Z μ D ξ a N
  z : Z × ℝ → Sample
  rate : ξ/2 ≤ a
  log : Real.log 10 ≤ 4*(ξ*N)
  radius : 2*(ξ*N) ≤ s
  realKernel : ∀ᵐ v ∂(μ : Measure Fourier), realPart v = v
  my : Measurable (fun ω => kernel16 (z ω).DH)
  mc : Measurable (fun ω => nuc ((z ω).DA - (z ω).DB))
  valid : ∀ ω ∉ spec.interpolated.excluded,
    (z ω).A = spec.model.A ω ∧ Good (z ω) s (ξ*N)
  path : NuclearPath (normalProduct spec.model.p : Measure (Z × ℝ))
    (fun ω => (z ω).DA) (fun ω => (z ω).DB) spec.stages (D*Real.exp (-7*(ξ*N)/2))

namespace Return
variable {μ : Law} (r : Return μ)

def complexDamped : Law :=
  letI := r.space
  (normalProduct r.spec.model.p).map r.my.aemeasurable
def damped : Law :=
  r.complexDamped.map realPart_lipschitz.continuous.measurable.aemeasurable
def error := (66*kernelCost+4*r.D)*Real.exp (-(r.ξ*r.N)/2)

theorem complexComparison :
    BLBound (μ : Measure Fourier) (r.complexDamped : Measure Fourier) r.error := by
  letI := r.space
  have ht : 0 ≤ r.ξ*r.N := by
    have hc := r.spec.small
    have hb := r.spec.pos.1
    have ha := r.spec.pos.2.2.2.2
    exact mul_nonneg (by linarith) (zero_le_one.trans r.spec.pos.2.2.2.1)
  rw [← r.spec.model.law,complexDamped,ProbabilityMeasure.toMeasure_map]
  refine (realreturn_exp (z:=r.z) ht r.log r.radius kernel16_bounds.choose_spec.1
    kernel16_bounds.choose_spec.2.1 r.spec.model.measurable r.my
    r.spec.interpolated.excluded_measurable r.mc r.path.integral_end
    (fun ω => (r.path.nuclear_end ω).nonneg) ?_
    (r.spec.interpolated.excluded_rare r.rate) r.path.tracecomp).2
  intro ω hω
  obtain ⟨he,hg⟩ := r.valid ω hω
  obtain ⟨hx,hn⟩ := r.spec.interpolated.good_spectrum hω
  refine ⟨hg.regular ?_,?_,(r.path.nuclear_end ω).norm_le⟩
  · have hh := hg.dampA
    rw [he] at hh
    exact r.spec.model.shift_gap ω hn _ _ hh
  · intro R hR
    rw [he] at hR
    exact r.spec.model.real_on_gap ω hx hn R hR

/-- Project the damped kernel to its real part before transporting the test.
This keeps the same cost because the real law is supported on fixed points. -/
theorem comparison : BLBound (μ : Measure Fourier) (r.damped : Measure Fourier) r.error := by
  intro f hf hb hl
  have hr := realPart_lipschitz.continuous
  have he : (∫ x, f x ∂(μ : Measure Fourier)) =
      ∫ x, f (realPart x) ∂(μ : Measure Fourier) :=
    integral_congr_ae (r.realKernel.mono fun _ h => congrArg f h.symm)
  rw [he, damped, ProbabilityMeasure.toMeasure_map,
    integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable]
  exact r.complexComparison (f ∘ realPart) (hf.comp hr) (fun _ => hb _) fun x y =>
    (hl _ _).trans (realPart_lipschitz.dist_le_mul x y |>.trans_eq (by simp))

end Return

/-- The measured test curve can depend on the test. Its derivative
may fail to exist on a null set. The endpoint error includes the
frequency truncation and smooth approximation of the test. -/
structure Link (μ ν : Law) where
  left : Return μ
  right : Return ν
  endpoint : ℝ
  variation : ℝ
  held : ∀ f : Fourier → ℝ, Continuous f → (∀ z, |f z| ≤ 1) →
    (∀ z w, |f z - f w| ≤ dist z w) → ∃ g : ℝ → ℝ, Secant.Piece g 0 variation ∧
      |(∫ z, f z ∂(left.damped : Measure Fourier)) - g 0| ≤ endpoint ∧
      |(∫ z, f z ∂(right.damped : Measure Fourier)) - g 1| ≤ endpoint

def Link.error {μ ν : Law} (l : Link μ ν) :=
  l.left.error + l.right.error + 2*l.endpoint + l.variation

theorem Link.comparison {μ ν : Law} (l : Link μ ν) :
    BLBound (μ : Measure Fourier) (ν : Measure Fourier) l.error := by
  intro f hf hb hl
  obtain ⟨g,hg,h₀,h₁⟩ := l.held f hf hb hl
  have he := hg.bound
  rw [sub_zero, Real.norm_eq_abs] at he
  have ha := l.left.comparison f hf hb hl
  have hz := l.right.comparison f hf hb hl
  unfold error
  rw [abs_le] at ha hz h₀ h₁ he ⊢
  constructor <;> linarith only [ha.1,ha.2,hz.1,hz.2,h₀.1,h₀.2,h₁.1,h₁.2,he.1,he.2]

/-- Endpoints separated by finitely many resets. The rate budget
is on scalar errors and includes all real-axis returns. -/
def Mesh (μ ν : Law) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (p : ℕ → Law) (e : ℕ → ℝ), p 0 = μ ∧ p n = ν ∧
    (∀ i < n, ∃ l : Link (p i) (p (i+1)), l.error ≤ e i) ∧
    3*Real.sqrt (∑ i ∈ Finset.range n, e i) ≤ B

theorem Mesh.bound {μ ν : Law} {B : ℝ} (h : Mesh μ ν B) :
    dist (ScaledLP.homeo.symm μ) (ScaledLP.homeo.symm ν) ≤ B := by
  obtain ⟨n,p,e,h₀,h₁,hl,hb⟩ := h
  have ht : BLBound (μ : Measure Fourier) (ν : Measure Fourier)
      (∑ i ∈ Finset.range n, e i) := by
    intro f hf hf' hf''
    let g (i : ℕ) := ∫ z, f z ∂(p i : Measure Fourier)
    have hh : |g 0 - g n| ≤ ∑ i ∈ Finset.range n, e i := by
      rw [← Finset.sum_range_sub' g]
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨l,hc⟩ := hl i (Finset.mem_range.mp hi)
      exact (l.comparison f hf hf' hf'').trans hc
    simpa only [g,h₀,h₁] using hh
  rw [ScaledLP.lp]
  exact (mul_le_mul_of_nonneg_left ht.lp (by norm_num : (0:ℝ) ≤ 3)).trans hb
end Critical.RealAxis
