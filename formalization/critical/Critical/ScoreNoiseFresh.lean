import Critical.ScoreNoiseTilt

/-!
# Testing one increment against arbitrary past-measurable weights

The fresh variable is independent of the past under the reference law.
Its distribution under the final law is allowed to be history-dependent.
-/
noncomputable section
namespace Critical.ScoreNoise
open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal ENNReal
set_option maxHeartbeats 650000

variable {Ω T E : Type*} [mΩ : MeasurableSpace Ω] [mT : MeasurableSpace T]
  [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Measure T} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {j : ℕ}

structure Fresh (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (j : ℕ)
    (Z : Ω → T) (P : Measure T) : Prop where
  adapted : Measurable[ℱ (j+1)] Z
  law : μ.map Z = P
  independent : Indep (ℱ j) (MeasurableSpace.comap Z mT) μ

namespace Fresh
variable {Z : Ω → T} (q : Fresh μ ℱ j Z P)
include q

theorem integrate {R : Ω → E} (hr : Measurable[ℱ j] R)
    (H : E × T → ℝ≥0∞) (hh : Measurable H) :
    (∫⁻ ω, H (R ω,Z ω) ∂μ) = ∫⁻ ω, ∫⁻ y, H (R ω,y) ∂P ∂μ := by
  have h : IndepFun R Z μ := indep_of_indep_of_le_left q.independent hr.comap_le
  have mr := hr.mono (ℱ.le _) le_rfl
  have mz := q.adapted.mono (ℱ.le _) le_rfl
  have hj := (indepFun_iff_map_prod_eq_prod_map_map mr.aemeasurable mz.aemeasurable).mp h
  rw [← lintegral_map hh (mr.prodMk mz),hj,q.law,lintegral_prod _ hh.aemeasurable]
  exact lintegral_map hh.lintegral_prod_right' mr

theorem step {R : Ω → E} (hr : Measurable[ℱ j] R)
    {D : E × T → ℝ≥0∞} {X : E × T → ℝ} {U : E → ℝ≥0}
    (hd : Measurable D) (hx : Measurable X) (hu : Measurable (fun x => (U x : ℝ)))
    (hn : ∀ (x : E) (s : ℝ), (∫⁻ y, D (x,y) * moment s (X (x,y)) ∂P) = normal s (U x)) :
    Step μ ℱ j (fun ω => D (R ω,Z ω)) (fun ω => X (R ω,Z ω)) (fun ω => U (R ω)) := by
  have hj := (hr.mono (ℱ.mono (Nat.le_succ j)) le_rfl).prodMk q.adapted
  refine ⟨hd.comp hj,hx.comp hj,hu.comp hr,?_⟩
  intro s F hf
  let H (z : (ℝ≥0∞ × E) × T) := z.1.1 * (D (z.1.2,z.2) * moment s (X (z.1.2,z.2)))
  have mh : Measurable H := by
    have h : Measurable (fun z : (ℝ≥0∞ × E) × T => (z.1.2,z.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    exact measurable_fst.fst.mul ((hd.comp h).mul
      ((measurable_const.mul (hx.comp h)).exp.ennreal_ofReal))
  refine (q.integrate (hf.prodMk hr) H mh).trans ?_
  apply lintegral_congr
  intro ω
  change (∫⁻ y, F ω * (D (R ω,y) * moment s (X (R ω,y))) ∂P) = _
  have h : Measurable (fun y : T => (R ω,y)) := measurable_const.prodMk measurable_id
  have hm : Measurable (fun y => D (R ω,y) * moment s (X (R ω,y))) :=
    (hd.comp h).mul ((measurable_const.mul (hx.comp h)).exp.ennreal_ofReal)
  rw [lintegral_const_mul _ hm,hn]

end Fresh

omit [IsProbabilityMeasure P] in
theorem gaussian_moment {Z : T → ℝ} {v : ℝ≥0} (hz : P.map Z = gaussianReal 0 v)
    (s : ℝ) : (∫⁻ y, moment s (Z y) ∂P) = normal s v := by
  have he : (∫ y, exp (s * Z y) ∂P) = exp ((v:ℝ)*s^2/2) := by
    simpa only [mgf,zero_mul,zero_add] using mgf_gaussianReal hz s
  have hi : Integrable (fun y => exp (s*Z y)) P := by
    by_contra h
    exact (exp_pos _).ne' (he.symm.trans (integral_undef h))
  exact (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ =>
    (exp_pos _).le)).symm.trans (congrArg ENNReal.ofReal he)

theorem anchor {t : Ω → ℝ} {v : ℝ≥0} (q : Fresh μ ℱ j t (gaussianReal 0 v))
    (hv : v ≠ 0) : Step μ ℱ j (fun _ => 1) (fun ω => -t ω/(v:ℝ)) (fun _ => v⁻¹) := by
  refine q.step (R := fun _ => ()) measurable_const (D := fun _ => 1)
    (X := fun z => -z.2/(v:ℝ)) (U := fun _ => v⁻¹)
    measurable_const (measurable_snd.neg.div_const _) measurable_const ?_
  intro _ s
  have hv' : (v:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have h := gaussian_moment (Z := id) (P := gaussianReal 0 v) Measure.map_id (-s/(v:ℝ))
  simp only [one_mul,moment,normal,id_eq,NNReal.coe_inv] at h ⊢
  simp_rw [show ∀ x : ℝ, s*(-x/(v:ℝ)) = -s/(v:ℝ)*x by intro x; ring]
  refine h.trans ?_
  congr 2
  field_simp
  ring

end Critical.ScoreNoise
