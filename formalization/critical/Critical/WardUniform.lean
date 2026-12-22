import Critical.WardEquation
import Critical.WardPrice
import Critical.LoopReading

/-! The fourth-order expression estimates the variance of the
actual finite cubic polynomial, uniformly in the initial body,
mollification scale, reference matrix and frequency truncation. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

open TwoLoop.Return FirstContact PAM4D
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {C : ℝ} {i : Cutoff} {Z : KineticMatrix}

theorem finite_variance (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (J : ℝ) :
    ∀ᶠ N in atTop, ∀ {M β δ : ℝ} {e : Endpoint} {x : Body} {i : Cutoff} {Q : KineticMatrix},
      N ≤ M → β ≤ 1 → Body.Safe β J M x → Body.AtPoint e M x →
      i.ε = Real.exp (-e.L) → matrixCube Q (2/Real.sqrt N) →
      Window N (Real.exp (e.run.time 0 + e.L)) →
      (Real.exp (e.run.time 0 + e.L)^2)^2 ≤ N^(1/8:ℝ) → δ ≤ 1/100 →
      ∀ s : Finset (Grid 4),
        |Outer.varianceActual m W i Q e.microscopicSquare x.2.1 e.q x.1 s -
          Outer.variancePoly m W i e Q x.1 s| ≤ e.q^2*N^(-δ)/3072 := by
  obtain ⟨C,hC,h⟩ := covariance_bound m
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (4*m.radius),
    ht.eventually (eventually_ge_atTop (196608*(30*C^2+8*J^2)))] with N hn hx hk
  intro M β δ e x i Q hm hb hs he hi hQ hw hu hd s
  have hp : N ≤ Real.exp e.L := by linarith only [hm,he.length,Real.add_one_le_exp e.L]
  obtain ⟨hf,hv⟩ := h (by linarith only [hp,hn]) (hx.trans hp)
  have he' : (Real.exp e.L)⁻¹ = i.ε := by rw [hi,Real.exp_neg]
  rw [he'] at hf hv
  rw [show Real.exp e.L = i.ε⁻¹ by rw [← he',inv_inv]] at hv
  have hr : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hh : matrixCube Q (1/8) := fun j k => (hQ j k).trans
    ((div_le_iff₀ (by linarith only [hr])).mpr (by linarith only [hr]))
  obtain ⟨h₁,h₂⟩ := Outer.cubic_variance m W i he.variance.symm hh hf x.1 s
  rw [abs_of_nonneg h₁]
  have hq := (he.bounds hs hb (by linarith only [hn]) hm).1
  have ha : e.microscopicSquare = i.ε^2 * Real.exp (e.run.time 0 + e.L)^2 := by
    rw [hi,← mul_pow,← Real.exp_add,show -e.L+(e.run.time 0+e.L)=e.run.time 0 by ring,
      sq,← Real.exp_add,← two_mul]
    rfl
  have hm' : |x.1-1| ≤ J*e.q/i.ε^2 := by rw [hi,he.length,he.variance];exact hs.bound.le
  have hz := Sixth.scaled i.positive (show 0 < e.microscopicSquare from Real.exp_pos _) e.hq
    (one_le_pow₀ hw.positive) ha (tsum_nonneg (covariance_nn m i.ε)) hv hm'
  have hl := Sixth.rate (by linarith only [hn]) hd hu (by positivity) hk hq
  exact h₂.trans (hz.trans ((mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans_eq (by ring)))

end Critical.Trajectory
