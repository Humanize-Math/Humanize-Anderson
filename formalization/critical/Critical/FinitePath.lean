import Critical.ProbeStep
import Critical.Regular
import Critical.Conclusion
import Critical.ProbeSelection

/-! The finite path package. At unbounded displacements a nonzero probe
triggers only a local continuation step. Compactness at the fixed initial
scale and backward iteration give tightness of the terminal displacement. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical.Trajectory
open Paths
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 800000
variable {K : Type*} [TopologicalSpace K] (d : Model K)
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ)

/-- Only real, deterministic quadratic tests are needed for continuation.
The Fourier coefficients of the test vector are damp(k) * w(k). -/
def Stays : Prop :=
  ∀ w : Grid 4 → ℂ, FourierForm.Bounded w → FourierForm.flip w = w →
    ∃ C : ℝ, 0 < C ∧ ∀ δ > 0, ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (d.plan i).Safe (d.plan i).base → ∀ a,
      TestStep d φ W MatrixProbe.diag w C δ i a j

omit [TopologicalSpace K] in
theorem displaced (i : Cutoff) (a : ℝ) :
    lawHomeo ((scheme d φ W u).displaced i a) = physicalLaw φ W i (parameter d i a) :=
  lawHomeo.apply_symm_apply _

variable {d φ W u}

omit [TopologicalSpace K] in
theorem Continue.steps {C : ℝ} {i : Cutoff} {a : ℝ} {j : ℕ} (h : Continue d C i a j) :
    MassSteps C d.η d.massRate j (d.last i) (V d i a) := by
  intro l hj hl
  have hh : ∀ k, j ≤ k → k ≤ d.last i → Alive d i a k := by
    intro k hjk hk
    refine Nat.decreasingInduction (motive := fun r _ => j ≤ r → Alive d i a r)
      (fun r hr ih hjr => (h.2 r hjr hr (ih (Nat.le_succ_of_le hjr))).1)
      (fun _ => h.1) hk hjk
  exact (h.2 l hj hl (hh (l+1) (Nat.le_succ_of_le hj) hl)).2.bound

omit [TopologicalSpace K] in
theorem Continue.mono {C D : ℝ} {i : Cutoff} {a : ℝ} {j : ℕ}
    (h : Continue d C i a j) (hle : C ≤ D) : Continue d D i a j := by
  refine ⟨h.1,fun k hk hk' ha => ?_⟩
  obtain ⟨hl,α,e,w,hα,hα',he,h₁,h₂,hi,hw⟩ := h.2 k hk hk' ha
  have hp := scale_pos k
  exact ⟨hl,α,e,w,hα,hα',he,h₁.trans (mul_le_mul_of_nonneg_right hle (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le),hi,hw⟩

theorem Stays.propagate (p : Stays d φ W u) (h : Control d φ W u) (z : MatrixProbe.Space) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ > 0, ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (d.plan i).Safe (d.plan i).base → ∀ a,
      δ ≤ probeTest (physicalLaw φ W i (parameter d i a)) MatrixProbe.q z →
      Continue d C i a j := by
  choose C hC hc using fun k =>
    p (MatrixProbe.tests z k) (MatrixProbe.tests_bounded z k) (MatrixProbe.tests_real z k)
  let D := ∑ k : Fin 4, C k
  have hd (k) : C k ≤ D :=
    Finset.single_le_sum (f := C) (fun l _ => (hC l).le) (Finset.mem_univ _)
  refine ⟨D,(hC 0).trans_le (hd 0),fun δ hδ => ?_⟩
  have hh (k : Fin 4) : ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      (d.plan i).Safe (d.plan i).base → ∀ a,
        δ/4 ≤ probeTest (physicalLaw φ W i (parameter d i a)) MatrixProbe.diag (MatrixProbe.tests z k) →
        Continue d D i a j := by
    obtain ⟨f,hf⟩ := MatrixProbe.diag_linear (MatrixProbe.tests_bounded z k)
    have h₀ : 0 < δ/4 := by positivity
    filter_upwards [hc k _ (half_pos h₀),
      test_continue (φ := φ) (W := W) (q := MatrixProbe.diag) (w := MatrixProbe.tests z k)
        h.rate (hC k) h₀ f hf] with j hj ht
    filter_upwards [hj] with i hi
    exact fun hs a he => (ht _ _ (hi hs a) he).mono (hd k)
  filter_upwards [eventually_all.mpr hh] with j hj
  filter_upwards [eventually_all.mpr hj] with i hi
  intro hs a ht
  obtain ⟨k,hk⟩ := MatrixProbe.select z (physical_real_symmetric φ W i _) ht
  exact hi k hs a hk

variable [CompactSpace K]
def Stays.control (p : Stays d φ W u) (h : Control d φ W u) :
    ProbeControl lawHomeo (scheme d φ W u) MatrixProbe.law where
  q := MatrixProbe.q
  measurable := MatrixProbe.measurable
  constant := 9
  large := by norm_num
  moments _ _ := .of_forall MatrixProbe.moments
  reaches i a hi := by
    change Tendsto i atTop (Cutoff.approach u) at hi
    refine .of_forall fun w => ?_
    obtain ⟨C,hC,hj⟩ := p.propagate h w
    refine ⟨C,d.η,d.massRate,hC,h.power,h.massRate,fun ε he => ?_⟩
    filter_upwards [hj ε he] with j hstep
    obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn (h.coordinate j).continuousOn
    refine ⟨L+L,?_⟩
    filter_upwards [hi.eventually hstep, hi.eventually h.strips,
      (d.diverges.comp hi).eventually (eventually_gt_atTop j)] with n hn hs hk
    intro hh
    rw [displaced] at hh
    change j < d.last (i n) at hk
    have hc := hn ((d.plan (i n)).safe hs) (a n) hh
    refine ⟨d.last (i n), hk.le, V d (i n) (a n), if_neg (lt_irrefl _), ?_, hc.steps⟩
    unfold V
    rw [if_pos hk,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (hL _ (Set.mem_univ _)) (hL _ (Set.mem_univ _)))

end Critical.Trajectory
