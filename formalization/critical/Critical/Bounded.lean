import Critical.FinitePath

/-! Section 15. A second choice of the screening parameters has its
own auxiliary midpoint. Nondegeneracy and escape force the true masses
to have bounded displacement for this new choice as well. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical.Trajectory
open Paths
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000

private theorem sequence_of_unbounded {A : Type*} (l : Filter A) [l.IsCountablyGenerated]
    {f : A → ℝ} (h : ¬∃ R : ℝ, 0 < R ∧ ∀ᶠ z in l, f z ≤ R) :
    ∃ z : ℕ → A, Tendsto z atTop l ∧ Tendsto (fun n => f (z n)) atTop atTop := by
  obtain ⟨s,hs⟩ := l.exists_antitone_basis
  have hex (n : ℕ) : ∃ z ∈ s n, (n:ℝ) ≤ f z := by
    by_contra! hh
    apply h
    refine ⟨(n:ℝ)+1,by positivity,?_⟩
    filter_upwards [hs.mem n] with z hz
    linarith [hh z hz]
  choose z hz hb using hex
  exact ⟨z,hs.tendsto hz,tendsto_atTop_mono hb tendsto_natCast_atTop_atTop⟩

private theorem positive {μ : Law} (h : QuadraticNonGaussian μ) : 0 < score μ := by
  obtain ⟨f,L,hf,he,hn⟩ := h
  apply score_positive
  refine ⟨⟨L,f,1,hf,fun R => by rw [he,one_mul]⟩,fun m v => ?_⟩
  rw [testLaw,ProbabilityMeasure.toMeasure_map]
  exact hn m v

variable {K : Type*} (d : Model K)

def relative (z : Cutoff × ℝ) := (z.2 - (d.plan z.1).base) / z.1.width

theorem restore (z : Cutoff × ℝ) : parameter d z.1 (relative d z) = z.2 := by
  rw [relative,parameter,mul_div_cancel₀ _ z.1.width_pos.ne',add_sub_cancel]

variable [TopologicalSpace K] [CompactSpace K] {d}
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {u : ℝ} {ν : ℝ → Law}

theorem Control.bounded (h : Control d φ W u) (p : Stays d φ W u)
    (hl : WindowLimit φ W u ν) (m : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ z in window φ W u (𝓝 m), |relative d z| ≤ R := by
  by_contra hn
  obtain ⟨z,hz,hdiv⟩ := sequence_of_unbounded _ hn
  have hi := ((window_spec φ W).mp hz).1
  let q := p.control h
  have hzero := quadratic_escape_of_paths
    (fun n => lawHomeo ((scheme d φ W u).displaced (z n).1 (relative d (z n))))
    (MatrixProbe.law : Measure MatrixProbe.Space) q.q q.measurable q.large (fun n => q.moments _ _)
    hdiv (q.reaches _ _ hi)
  have he (n : ℕ) : lawHomeo ((scheme d φ W u).displaced (z n).1 (relative d (z n))) =
      actual φ W (z n) := by rw [displaced,restore]; rfl
  simp_rw [he] at hzero
  exact (positive (hl.nonGaussian m)).ne (tendsto_nhds_unique hzero
    ((score_cont.tendsto _).comp ((hl.weak m).comp hz)))

omit [CompactSpace K] in
theorem Control.path (h : Control d φ W u) {R : ℝ} (hr : 0 < R) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u, ∀ a : ℝ, |a| ≤ R →
      ∀ k ∈ Finset.Ico j (d.last i), Alive d i a k ∧
        dist (lawHomeo.symm (physicalLaw φ W i (parameter d i a)))
          (lawAt d φ W i a k) ≤ Real.exp (-(d.rate/2) * scale k) := by
  obtain ⟨C,hC,hstep⟩ := h.localStep R hr
  have he : ∀ᶠ k in atTop, 2*C*Real.exp (-d.rate*scale k) ≤
      Real.exp (-(d.rate/2)*scale k) := by
    have hu := (scale_exp_tendsto (half_pos h.rate)).const_mul (2*C)
    rw [mul_zero] at hu
    filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one)] with k hk
    have hh := mul_le_mul_of_nonneg_right hk.le (Real.exp_pos (-(d.rate/2)*scale k)).le
    rwa [mul_assoc, ← Real.exp_add, show -(d.rate/2)*scale k + -(d.rate/2)*scale k =
      -d.rate*scale k by ring, one_mul] at hh
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (he.and (shadow (X:=Laws) hC h.rate))
  filter_upwards [hstep, continue_bounded hC h.power h.massRate hr.le,
    eventually_ge_atTop J] with j hj hcont hJj
  filter_upwards [hj,h.strips] with i hi hs
  intro a ha k hk
  obtain ⟨hjk,hk⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hstart,hadj⟩ := hi ((d.plan i).safe hs) a ha
  have hv : V d i a (d.last i) = a := if_neg (lt_irrefl _)
  have hh := hcont (d.last i) (hjk.trans hk.le) (V d i a) (Alive d i a) hstart
    (by rw [hv]; exact ha) (fun l hjl hlk hl hb => ⟨(hadj l hjl hlk hl hb).1,
      (hadj l hjl hlk hl hb).2.1.bound⟩)
  obtain ⟨hb,hk'⟩ := hJ k (hJj.trans hjk)
  refine ⟨(hh k hjk hk.le).1,?_⟩
  have heq : lawAt d φ W i a (d.last i) = lawHomeo.symm
      (physicalLaw φ W i (parameter d i a)) := by rw [lawAt,if_neg (lt_irrefl _)]
  rw [← heq]
  apply le_trans _ hb
  apply hk' _ hk.le _
  intro l hl hl'
  have hu := hh (l+1) (Nat.le_succ_of_le (hjk.trans hl)) hl'
  exact (hadj l (hjk.trans hl) hl' hu.1 hu.2.1).2.2.distance
end Critical.Trajectory
