import Critical.AlarmColumnFirst
import Critical.AlarmColumnDistortion

/-! First absolute moment of a physical column jump, in terms of the
largest one-site activation probability under the unaltered law. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Decay Modes Set
open scoped FixedMass InnerProductSpace
local instance colAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {w δ κ C γ M R J : ℝ} {a : RealAxis.HeatSymbol} {d : Kinetic}
    {p q : Medium a d (w^2) δ} {x : UnitTorus}
    {G : KineticMatrix} {hG : matrixCube G (1/8)} {f : UnitTorusL2}



variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]



omit [MeasurableSpace Z] in
theorem difference_row (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ) (hk : 0 < κ)
    (ht : p.Transfer w κ) (b : Cover w) (i : Fin b.n)
    (Y : Fin b.n → Z → ℝ) (z : Z)
    (hΔ : ∀ j, ‖slice b j ((q.U-p.U) (q.state unitVector))‖ ≤ Y j z) :
    ‖slice b i (p.state unitVector-q.state unitVector)‖ ≤ sampleRow δ κ b i Y z := by
  have he : p.state unitVector-q.state unitVector = p.step.R ((q.U-p.U) (q.state unitVector)) := by
    have hh := q.perturb p (Stay.wave 0)
    exact sub_eq_iff_eq_add.mpr ((eq_sub_iff_add_eq.mp hh).symm.trans (add_comm _ _))
  rw [he]
  have hb := ball_sum hw hu hd hk ht b ((q.U-p.U) (q.state unitVector)) (b.center i) 1
  rw [one_mul] at hb
  have hg := green_nonneg hd κ 1
  exact ((slice_ball b i _).trans hb).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hΔ j) (Real.exp_pos _).le)
    (by positivity))

omit [IsProbabilityMeasure μ] in
theorem sample_first (hw : 0 < w) (hd : 0 < δ) (hk : 0 < κ)
    (b : Cover w) (p q : Z → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ)
    (ht : ∀ z, (p z).Transfer w κ) (h : Located (sampleDual hw hG x) x w C γ)
    {Y : Fin b.n → Z → ℝ} (hy : ∀ j, Integrable (Y j) μ) (hM : 0 ≤ M)
    (hb : ∀ j, (∫ z, Y j z ∂μ) ≤ M)
    (hΔ : ∀ z i, ‖slice b i (((q z).U-(p z).U) ((q z).state unitVector))‖ ≤ Y i z) :
    (∫ z, ‖unitHeat (show 0 < w^2/8 by positivity) ((p z).effective unitVector) x -
      unitHeat (show 0 < w^2/8 by positivity) ((q z).effective unitVector) x‖ ∂μ) ≤
      sampleCost C γ*(greenCost δ κ 1*M)/w^2 := by
  let f := sampleDual hw hG x
  have hr (i) := row_estimate hw h.unit hd hk b i hy hM hb
  have hi (i) (_ : i ∈ Finset.univ) := (hr i).1.const_mul ‖slice b i f‖
  let F (z) := ‖⟪f,(p z).state unitVector - (q z).state unitVector⟫_ℂ‖
  have he (z : Z) : F z ≤ ∑ i, ‖slice b i f‖ * sampleRow δ κ b i Y z :=
    (slice_pair b _ _).trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (difference_row hw h.unit hd hk (ht z) b i Y z (hΔ z))
        (norm_nonneg _))
  simp_rw [sample_formula hw,← inner_sub_right,sub_sub_sub_cancel_right]
  have hh := greenCost_nonneg hd κ 1
  by_cases hu : Integrable F μ
  · have hl := integral_mono hu (integrable_finset_sum _ hi) he
    rw [integral_finset_sum _ hi] at hl
    simp_rw [integral_const_mul] at hl
    exact hl.trans (h.bounded b (mul_nonneg hh hM) _ fun i => (hr i).2)
  · have hc := sampleCost_nonneg h.bound γ
    exact (integral_undef hu).le.trans (by positivity)

def sampleCharge (C γ δ κ M : ℝ) :=
  sampleCost C γ*(greenCost δ κ 1*(M*stateCost δ κ*(2*4+1)^4))

theorem sampleCharge_nonneg (hc : 0 ≤ C) (hd : 0 < δ) (hm : 0 ≤ M) (γ κ : ℝ) :
    0 ≤ sampleCharge C γ δ κ M :=
  mul_nonneg (sampleCost_nonneg hc _) (mul_nonneg (greenCost_nonneg hd _ _)
    (mul_nonneg (mul_nonneg hm (stateCost_nonneg hd _)) (by norm_num)))

theorem sample_rare (hw : 0 < w) (hd : 0 < δ) (hk : 0 < κ)
    (b : Cover w) (p q : Z → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ)
    (ht : ∀ z, (p z).Transfer w κ) (ht' : ∀ z, (q z).Transfer w κ)
    (h : Located (sampleDual hw hG x) x w C γ)
    (hM : 0 ≤ M) (hJ : 0 ≤ J) (A : Fin b.n → Set Z)
    (hm : ∀ j, MeasurableSet (A j)) (ha : ∀ j, μ.real (A j) ≤ J)
    (hΔ : ∀ z, ‖(p z).U-(q z).U‖ ≤ M/w^2)
    (hl : ∀ z i u, Inside u (b.center i) w →
      Inside (((p z).U-(q z).U) u) (b.center i) (2*w) ∧
      ((∀ j ∈ neighborhood b i 4, z ∉ A j) → ((p z).U-(q z).U) u = 0)) :
    (∫ z, ‖unitHeat (show 0 < w^2/8 by positivity) ((p z).effective unitVector) x -
      unitHeat (show 0 < w^2/8 by positivity) ((q z).effective unitVector) x‖ ∂μ) ≤
      sampleCharge C γ δ κ M*J/w^2 := by
  have he := mul_nonneg hM (stateCost_nonneg hd κ)
  obtain ⟨Y,hy,hb,hs⟩ := rare_cover b hw h.unit he hJ A hm ha
  refine (sample_first hw hd hk b p q ht h hy (by positivity) hb ?_).trans_eq
    (by unfold sampleCharge; ring)
  intro z i
  exact hs i z _ (local_dose hw h.unit hd hk (ht' z) b i hM (hΔ z) (fun u hu => (hl z i u hu).1))
    (fun hz => absent_dose _ _ b i (fun u hu => (hl z i u hu).2 hz))

end Critical.Shield.Alarm.Mass
