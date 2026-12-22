import Critical.Trajectory

/-! Section 12.4. A nonzero quadratic test at the physical endpoint
propagates backwards to every sufficiently large dyadic scale. The
first-exit argument requires estimates only at a single step and only
while the test is positive by a fixed margin. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

theorem detector_diff (x y : ℝ) :
    |quadraticDetector x - quadraticDetector y| ≤ |x-y| := by
  have hh : quadraticDetector x - quadraticDetector y =
      (x-y)*(x+y) / ((1+x^2)*(1+y^2)) := by
    unfold quadraticDetector
    field_simp
    ring
  rw [hh, abs_div, abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2)),
    div_le_iff₀ (by positivity), abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x-1/2),sq_nonneg (y-1/2),
    sq_nonneg (x+1/2),sq_nonneg (y+1/2),sq_nonneg (x*y)]

namespace Trajectory
open Paths Dyadic

def probeScale (f : Fourier →L[ℝ] ℝ) : ℝ := max 1 ‖f‖

variable {U : Type*} {q : Fourier → U → ℝ} {w : U}

theorem detector_law (f : Fourier →L[ℝ] ℝ) (hf : ∀ x, q x w = f x) (μ ν : Laws) :
    |probeTest (lawHomeo μ) q w - probeTest (lawHomeo ν) q w| ≤
      probeScale f * dist μ ν := by
  unfold probeTest
  simp_rw [hf]
  have hK : 1 ≤ probeScale f := le_max_left _ _
  apply BLControl.scaled (P := lawHomeo) ScaledLP.BL μ ν hK
  · unfold quadraticDetector
    exact (f.continuous.pow 2).div (continuous_const.add (f.continuous.pow 2))
      (fun x => by positivity)
  · intro x
    exact (show |quadraticDetector (f x)| ≤ 1 from quadraticDetector_bound _).trans hK
  · intro x y
    refine (detector_diff _ _).trans ?_
    rw [← map_sub, dist_eq_norm, ← Real.norm_eq_abs]
    exact (f.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable {K : Type*} (d : Model K)
    {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def Continue (C : ℝ) (i : Cutoff) (a : ℝ) (j : ℕ) :=
  Alive d i a (d.last i) ∧ ∀ l, j ≤ l → l < d.last i →
    Alive d i a (l+1) → Alive d i a l ∧ Step d C i a l

/-- Only use the test at the upper end of the current strip. -/
def TestStep (q : Fourier → U → ℝ) (w : U) (C δ : ℝ) (i : Cutoff) (a : ℝ) (j : ℕ) :=
  (δ ≤ probeTest (physicalLaw φ W i (parameter d i a)) q w → Alive d i a (d.last i)) ∧
  ∀ l, j ≤ l → l < d.last i → Alive d i a (l+1) →
    δ ≤ probeTest (lawHomeo (lawAt d φ W i a (l+1))) q w →
    Alive d i a l ∧ Step d C i a l ∧
      RealAxis.Mesh (lawHomeo (lawAt d φ W i a l)) (lawHomeo (lawAt d φ W i a (l+1)))
        (C * Real.exp (-d.rate * scale l))

variable {d φ W}
theorem test_continue {C ε : ℝ} (hc : 0 < d.rate) (hC : 0 < C) (hε : 0 < ε)
    (f : Fourier →L[ℝ] ℝ) (hf : ∀ x, q x w = f x) :
    ∀ᶠ j in atTop, ∀ i a, TestStep d φ W q w C (ε/2) i a j →
      ε ≤ probeTest (physicalLaw φ W i (parameter d i a)) q w → Continue d C i a j := by
  have hp : 0 < probeScale f := zero_lt_one.trans_le (le_max_left _ _)
  have he : Tendsto (fun j => probeScale f * expo C d.rate j) atTop (𝓝 0) := by
    simpa [expo] using ((scale_exp_tendsto hc).const_mul (2*C)).const_mul (probeScale f)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (expo_diff hC hc)
  filter_upwards [eventually_ge_atTop J,he.eventually (gt_mem_nhds (half_pos hε))]
    with j hj hsmall
  intro i a h htest
  let z := lawAt d φ W i a
  let k := d.last i
  have hz : lawHomeo (z k) = physicalLaw φ W i (parameter d i a) := by
    unfold z k lawAt
    rw [if_neg (lt_irrefl _), lawHomeo.apply_symm_apply]
  have ha := h.1 (le_trans (half_le_self hε.le) htest)
  have persist (l : ℕ) (hl : j ≤ l) (hk : l ≤ k) :
      Alive d i a l ∧ dist (z k) (z l) ≤ expo C d.rate l ∧
        ε/2 ≤ probeTest (lawHomeo (z l)) q w := by
    refine Nat.decreasingInduction (motive := fun r _ => j ≤ r →
      Alive d i a r ∧ dist (z k) (z r) ≤ expo C d.rate r ∧
        ε/2 ≤ probeTest (lawHomeo (z r)) q w) ?_ ?_ hk hl
    · intro r hr ih hjr
      obtain ⟨ha',hd,ht⟩ := ih (Nat.le_succ_of_le hjr)
      obtain ⟨hlive,_,hmesh⟩ := h.2 r hjr hr ha' ht
      have hd' : dist (z k) (z r) ≤ expo C d.rate r := by
        have hdist : dist (z r) (z (r+1)) ≤ C * Real.exp (-d.rate * scale r) :=
          hmesh.distance
        rw [dist_comm] at hdist
        linarith only [dist_triangle (z k) (z (r+1)) (z r),hd,hdist,hJ r (hj.trans hjr)]
      refine ⟨hlive,hd',?_⟩
      have hu := (detector_law f hf (z k) (z r)).trans
        (mul_le_mul_of_nonneg_left (hd'.trans (expo_anti hC hc hjr)) hp.le)
      rw [hz] at hu
      linarith only [(abs_le.mp hu).2, hsmall, htest]
    · intro _
      rw [hz, dist_self]
      exact ⟨ha,expo_nonneg hC d.rate k,le_trans (half_le_self hε.le) htest⟩
  refine ⟨ha,fun l hl hk _ => ?_⟩
  obtain ⟨ha',_,ht⟩ := persist (l+1) (Nat.le_succ_of_le hl) hk
  obtain ⟨h₁,h₂,_⟩ := h.2 l hl hk ha' ht
  exact ⟨h₁,h₂⟩

end Trajectory
end Critical
