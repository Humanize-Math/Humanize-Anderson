import Critical.WardUniform
import Critical.WardCrude
import Critical.WardSmall

/-! A uniform square-integrability bound for the approximating
polynomial. This estimate does not need the unknown measured variance. -/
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

theorem finite_upper (m : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (J : ℝ) :
    ∀ᶠ N in atTop, ∀ {M β : ℝ} {e : Endpoint} {x : Body} {i : Cutoff} {Q : KineticMatrix},
      N ≤ M → β ≤ 1 → Body.Safe β J M x → Body.AtPoint e M x →
      i.ε = Real.exp (-e.L) → matrixCube Q (2/Real.sqrt N) →
      Window N (Real.exp (e.run.time 0 + e.L)) →
      (Real.exp (e.run.time 0 + e.L)^2)^2 ≤ N^(1/8:ℝ) →
      ∀ s : Finset (Grid 4),
        Outer.varianceActual m W i Q e.microscopicSquare x.2.1 e.q x.1 s ≤ 2*e.q := by
  obtain ⟨C,hC,h⟩ := covariance_bound m
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (8*m.radius),
    ht.eventually (eventually_ge_atTop (196608*(8*C+4*|J|))),
    finite_variance m W J] with N hn hx hk hvar
  intro M β e x i Q hm hb hs he hi hQ hw hu s
  have hp : N ≤ Real.exp e.L := by linarith only [hm,he.length,Real.add_one_le_exp e.L]
  obtain ⟨hf,hv⟩ := h (L := Real.exp e.L) (by linarith only [hp,hn]) (by linarith only [hp,hx,hn])
  have he' : (Real.exp e.L)⁻¹ = i.ε := by rw [hi,Real.exp_neg]
  rw [he'] at hf hv
  rw [show Real.exp e.L = i.ε⁻¹ by rw [← he',inv_inv]] at hv
  have hr : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hh : matrixCube Q (1/8) := fun j k => (hQ j k).trans
    ((div_le_iff₀ (by linarith only [hr])).mpr (by linarith only [hr]))
  have hq := (he.bounds hs hb (by linarith only [hn]) hm).1
  have ha : e.microscopicSquare = i.ε^2 * Real.exp (e.run.time 0 + e.L)^2 := by
    rw [hi,← mul_pow,← Real.exp_add,show -e.L+(e.run.time 0+e.L)=e.run.time 0 by ring,
      sq,← Real.exp_add,← two_mul]
    rfl
  have hm' : |x.1-1| ≤ J*e.q/i.ε^2 := by rw [hi,he.length,he.variance];exact hs.bound.le
  have hl := Sixth.rate (by linarith only [hn]) (by norm_num : (0:ℝ) ≤ 1/100)
    hu (by positivity) hk hq
  rw [neg_zero,Real.rpow_zero] at hl
  have ht' : 0 < e.microscopicSquare := Real.exp_pos _
  have hz := Sixth.size i.positive ht' e.hq (one_le_pow₀ hw.positive) ha hv hm' hC hl
  obtain ⟨h₁,h₂⟩ := Outer.wick_series m i hn hx (hm.trans_eq he.length.symm) hw hi hQ
  have hg := Outer.symbol_limits ht' hh 0
  have h₃ := hvar hm hb hs he hi hQ hw hu (by norm_num : (0:ℝ) ≤ 1/100) s
  rw [neg_zero,Real.rpow_zero,mul_one] at h₃
  have h₄ : e.q ≤ 1 :=
    hq.trans ((div_le_iff₀ (by linarith only [hn])).mpr (by linarith only [hn]))
  exact Sixth.upper e.hq h₄ hz (Outer.fourth_bound m W i ht' hh hf h₁ h₂ s)
    ((abs_of_pos hg.1).trans_le hg.2) h₃

end Critical.Trajectory
