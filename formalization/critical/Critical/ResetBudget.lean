import Critical.PhysicalMesh

/-! Section 10. Polynomially many changes of reference are paid for
before passing from bounded Lipschitz distance to the probability metric. -/
noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N C r : ℝ} {μ ν : Law}

def Anchor.sized (x : Anchor φ W) (N C r : ℝ) :=
  x.D ≤ C ∧ 10*r*N ≤ x.ξ*x.N ∧ x.ξ*x.N ≤ N

def Arc.sized (p : Arc φ W) (N C r : ℝ) :=
  p.scale = N ∧ (p.point 0).sized N C r ∧ (p.point 1).sized N C r ∧
  p.variation ≤ C*Real.exp (-5*r*N)

def charge (C : ℝ) := 2*(66*kernelCost+4*C) + 2*(testModes.constant+2) + C

theorem charge_nn (hC : 0 ≤ C) : 0 ≤ charge C := by
  have hk : 0 ≤ kernelCost := kernel16_bounds.choose_spec.1
  have ht : 0 ≤ testModes.constant := torusOperatorKernelH5_norm_le.choose_spec.1
  unfold charge
  positivity

theorem Arc.bound {p : Arc φ W} (h : p.sized N C r) (hC : 0 ≤ C) (hr : 20*r ≤ 1) :
    p.error ≤ charge C * Real.exp (-5*r*N) := by
  have hn := p.large.trans_eq h.1
  have hl := mul_le_mul_of_nonneg_right hr (zero_le_one.trans hn)
  have hk : 0 ≤ kernelCost := kernel16_bounds.choose_spec.1
  have ht : 0 ≤ testModes.constant := torusOperatorKernelH5_norm_le.choose_spec.1
  have endcost (x : Anchor φ W) (hx : x.sized N C r) :
      (66*kernelCost+4*x.D)*Real.exp (-(x.ξ*x.N)/2) ≤
        (66*kernelCost+4*C)*Real.exp (-5*r*N) :=
    mul_le_mul (by linarith only [hx.1]) (Real.exp_le_exp.mpr (by linarith only [hx.2.1]))
      (Real.exp_pos _).le (by positivity)
  have tail (x : Anchor φ W) (hx : x.sized N C r) :
      x.tail p.scale ≤ (testModes.constant+2)*Real.exp (-5*r*N) := by
    rw [Anchor.tail,approximationCost,h.1,add_mul,mul_left_comm,← Real.exp_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [hx.2.2,hl,hn])) ht) (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hl,hn])) (by norm_num))
  have he := max_le (tail _ h.2.1) (tail _ h.2.2.1)
  unfold error ε charge
  linarith only [he,endcost _ h.2.1,endcost _ h.2.2.1,h.2.2.2]

def Resets (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (μ ν : Law) (N C r : ℝ) : Prop :=
  ∃ (n : ℕ) (p : ℕ → Law), p 0 = μ ∧ p n = ν ∧
    (n:ℝ) ≤ C*N^5 ∧
    ∀ i < n, ∃ l : Arc φ W, (l.point 0).law = p i ∧ (l.point 1).law = p (i+1) ∧
      l.sized N C r

theorem eventual_resets (hr : 0 < r) (hs : 20*r ≤ 1) (hC : 0 < C) :
    ∀ᶠ N in atTop, ∀ {μ ν}, Resets φ W μ ν N C r →
      PhysicalMesh φ W μ ν (C*Real.exp (-r*N)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (3*r)
    (by positivity)).const_mul (9*C*charge C)
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (sq_pos_of_pos hC))] with N hn
  intro μ ν hd
  obtain ⟨n,p,h₀,h₁,hk,hl⟩ := hd
  refine ⟨n,p,fun _ => charge C*Real.exp (-5*r*N),h₀,h₁,?_,?_⟩
  · intro i hi
    obtain ⟨l,ha,hb,hc⟩ := hl i hi
    exact ⟨l,ha,hb,Arc.bound hc hC.le hs⟩
  have hc := charge_nn hC.le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have he := mul_le_mul_of_nonneg_right hn (sq_nonneg (Real.exp (-r*N)))
  rw [mul_pow C]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hk (show 0 ≤ charge C*Real.exp (-5*r*N) by positivity))
    (sq_nonneg _)).trans (le_trans (le_of_eq ?_) he)
  rw [show N^(5:ℝ) = N^(5:ℕ) by simpa using Real.rpow_natCast N 5]
  rw [show -5*r*N = -(3*r)*N + (-r*N + -r*N) by ring,Real.exp_add,Real.exp_add]
  ring

end Critical.RealAxis
