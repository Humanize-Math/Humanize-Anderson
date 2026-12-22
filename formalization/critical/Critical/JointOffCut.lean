import Critical.JointOffBridge

/-! A tape completed by a smooth cutoff, and the deterministic error
of integrating its exterior kernel. Centering constants are those of
the original tape. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 590000

variable {k : ℕ}

def wipe (u : ℝ) (y : UnitTorus) (b : Tape k) : Tape k :=
  fun l => ⟨fun x => (cutoff u y x : ℂ)*((b l x).re:ℂ),by fun_prop⟩

theorem wipe_measurable (u : ℝ) (y : UnitTorus) (k : ℕ) :
    Measurable (wipe u y (k := k)) := by
  let c : FieldSample := ⟨fun x => cutoff u y x,by fun_prop⟩
  let re : C(ℂ,ℂ) := ⟨fun z => z.re,by fun_prop⟩
  have hm : Continuous (fun f : FieldSample => re.comp f) :=
    ContinuousMap.continuous_postcomp re
  exact measurable_pi_lambda _ fun l => ((continuous_const (y := c)).mul (hm.comp
    (continuous_apply l : Continuous (fun b : Tape k => b l)))).measurable

theorem wipe_exact {u : ℝ} (hu : 0 < u) (y : UnitTorus) (b : Tape k)
    (l : Fin (k+2)) (x : UnitTorus) (hx : 4*u ≤ dist x y) :
    (wipe u y b l x).re = (b l x).re := by
  simp only [wipe,ContinuousMap.coe_mk,cutoff_one hu hx,Complex.ofReal_one,one_mul,Complex.ofReal_re]

theorem wipe_local {u : ℝ} (hu : 0 < u) {y : UnitTorus} {b b' : Tape k}
    (h : ∀ l, ∀ x ∈ (Metric.ball y (3*u))ᶜ, (b l x).re = (b' l x).re) :
    ∀ l x, wipe u y b l x = wipe u y b' l x := by
  intro l x
  simp only [wipe,ContinuousMap.coe_mk]
  by_cases hx : x ∈ Metric.ball y (3*u)
  · rw [cutoff_zero hu (Metric.mem_ball.mp hx).le,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [h l x hx]

namespace Replay
variable {β D E t u : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {p : Course (Space Ω) m} {ht : 0 < t} {V : Space Ω → UnitTorusOperator}

variable (h : Replay W φ m p k ht V D E)

theorem compare (hu : 0 < u) (hd : D ≤ u) (y z : UnitTorus) (ψ : Test) (b : Tape k) :
    |h.read ψ (move (-z) b) - h.read (removed (2*u) (y-z) ψ) (move (-z) b) -
      (h.read ψ (move (-z) (wipe u y b)) -
        h.read (removed (2*u) (y-z) ψ) (move (-z) (wipe u y b)))| ≤ ‖ψ‖*E := by
  let b₁ := move (-z) b
  let b₂ := move (-z) (wipe u y b)
  let A (f : Test) (t : Tape k) (p : UnitTorus × UnitTorus) :=
    f p*(physicalHeatSmoothedKernel ht (h.T t) p).re
  let ν := (volume : Measure UnitTorus).prod (volume : Measure UnitTorus)
  have hi (f : Test) (t : Tape k) : Integrable (A f t) ν :=
    (f.continuous.mul (Complex.continuous_re.comp
      (continuous_physicalHeatSmoothedKernel ht (h.T t)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let g := removed (2*u) (y-z) ψ
  have he (f t) : h.read f t = ∫ p, A f t p ∂ν := by
    rw [read,physicalFullKernelCellPairing,univ_prod_univ,Measure.restrict_univ]
  rw [he,he,he,he,← integral_sub (hi ψ b₁) (hi g b₁),← integral_sub (hi ψ b₂) (hi g b₂),
    ← integral_sub ((hi ψ b₁).sub' (hi g b₁)) ((hi ψ b₂).sub' (hi g b₂)),← Real.norm_eq_abs]
  suffices hh : ∀ p : UnitTorus × UnitTorus,
      ‖A ψ b₁ p - A g b₁ p - (A ψ b₂ p - A g b₂ p)‖ ≤ ‖ψ‖*E by
    simpa only [measureReal_univ_eq_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hh)
  rintro ⟨x,a⟩
  let c := cutoff (2*u) (y-z) x
  have hg : ψ (x,a)-g (x,a) = c*ψ (x,a) := by
    change ψ (x,a)-(1-c)*ψ (x,a) = _
    ring
  simp only [A,← sub_mul,hg,← mul_sub,← Complex.sub_re]
  by_cases hx : dist x (y-z) ≤ 3*(2*u)
  · rw [show c = 0 from cutoff_zero (by positivity) hx,zero_mul,zero_mul,norm_zero]
    exact mul_nonneg (norm_nonneg _) h.error
  have hh := h.close x a b₁ b₂ (by
    intro l v hv
    have h₀ : dist x (y-z) ≤ D+dist (v- -z) y := by
      rw [show dist (v- -z) y = dist v (y-z) by rw [sub_neg_eq_add,← dist_sub_right _ _ z,
        add_sub_cancel_right]]
      exact (dist_triangle x v _).trans (add_le_add
        ((dist_comm _ _).trans_le (Metric.mem_closedBall.mp hv)) le_rfl)
    change (b l (v- -z)).re = (wipe u y b l (v- -z)).re
    rw [wipe_exact hu y b l _ (by linarith only [hu,h₀,hx,hd])])
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (cutoff_range _ _ _).1]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (cutoff_range _ _ _).2).trans
    (ψ.norm_coe_le_norm _)) ((Complex.abs_re_le_norm _).trans hh) (norm_nonneg _) (norm_nonneg _)

end Replay
end Critical.Shield.Alarm.OffBall




