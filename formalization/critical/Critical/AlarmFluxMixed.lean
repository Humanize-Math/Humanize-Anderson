import Critical.AlarmFluxVelocity

/-! Uniform localization for the sum and the two terms in the
polarization of the nonlinear kernel. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


variable {A H b c w D : ℝ} {j : ℕ} {F G : Tape j → Test}

theorem loose (h : Source.Local F w A b) (ha : A ≤ H) : Source.Local F w H b := by
  constructor
  · intro s x y
    exact (h.decay s x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (by positivity)) (Real.exp_pos _).le)
  intro R hr z s u he x y hx hy
  exact (h.near R hr z s u he x y hx hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (by positivity)) (Real.exp_pos _).le)

theorem sum_local (hf : Source.Local F w H b) (hg : Source.Local G w H b) :
    Source.Local (fun z => F z + G z) w (2*H) b := by
  constructor
  · intro s x y
    exact (abs_add_le _ _).trans ((add_le_add (hf.decay s x y)
      (hg.decay s x y)).trans_eq (by ring))
  intro R hr z s u he x y hx hy
  simp only [ContinuousMap.add_apply]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hf.near R hr z s u he x y hx hy)
    (hg.near R hr z s u he x y hx hy)).trans_eq (by ring))

theorem local_mixed (hc : 0 < c) (hb : 0 < b) (hd : 0 ≤ D) (hh : 0 ≤ H) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w →
    ∀ {M : Test}, Link M w D c → ∀ {j : ℕ} {F G : Tape j → Test},
      Source.Local F w H b → Source.Local G w H b →
      Source.Local (fun u => mixedSlot M (F u) (G u)) w B γ := by
  obtain ⟨B,γ,hB,hγ,h⟩ := local_flow hc hb hd (by positivity : 0 ≤ 2*H)
  refine ⟨2*(2*B),γ,by positivity,hγ,?_⟩
  intro w hw M hM j F G hf hg
  have hh' : H ≤ 2*H := by linarith
  have hB' : B ≤ 2*B := by linarith
  exact ((h hw hM (sum_local hf hg)).sub (h hw hM (loose hf hh'))).sub
    (loose (h hw hM (loose hg hh')) hB')

theorem seen {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w R T H : ℝ}, 0 < w → 0 < R → 0 ≤ T → 0 ≤ H →
      ∀ ψ : Test, (∀ x y, ‖ψ (x,y)‖ ≤ T/R^2*coarsePolynomialWeight R x) →
      ∀ {j : ℕ} {F : Tape j → Test}, Source.Local F w H b → ∀ (Y : Z → Tape j) z,
        |(w/R)^2*observed μ Y F ψ z| ≤ 2*C*T*H := by
  obtain ⟨C,hC,h⟩ := tested_cost hb
  refine ⟨C,hC,?_⟩
  intro w R T H hw hr ht hh ψ hψ j F hf Y z
  let X := physicalKernelSourceCellPairing (joint (F ∘ Y)) ψ univ
  have hu (v : Z) : |X v| ≤ C*T*H/(w/R)^2 := by
    unfold X physicalKernelSourceCellPairing
    rw [univ_prod_univ,Measure.restrict_univ]
    exact h hw hr ht hh ψ (F (Y v)) hψ (hf.edges _)
  have he := norm_integral_le_of_norm_le_const (μ := μ) (f := X) (C := C*T*H/(w/R)^2)
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hu z)
  rw [measureReal_univ_eq_one,mul_one,Real.norm_eq_abs] at he
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hu z) he))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark

