import Critical.OriginFunctions

/-! Exact quadratic contraction of a physically shifted Fourier mode.
There is no truncation of the lattice spectrum. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Gaussian
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Origin Trajectory.Body TwoLoop.Physical TwoLoop.Return Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)

def energyTerm (k l : I) (z : Ω) :=
  shortAt a (l+k) * ‖Outer.ξ φ W i l z‖^2

theorem energy_sum (k : I) (z : Ω) :
    HasSum (fun l => energyTerm a φ W i k l z)
      (bilinear a k (φ.sample W i.ε z) (φ.sample W i.ε z)) := by
  rw [bilinear_eq,retain_sample]
  let u := torusMultiplication (φ.sample W i.ε z) (e k)
  refine ((Equiv.addRight k).hasSum_iff.mpr (plane_sum a u)).congr_fun ?_
  intro l
  change _ = shortAt a (l+k) * ‖⟪e (l+k),torusMultiplication (φ.sample W i.ε z) (e k)⟫_ℂ‖^2
  rw [Outer.ξ_entry,add_sub_cancel_right]
  rfl

theorem energy_mean (k : I) {Q : KineticMatrix}
    (hQ : ∀ l, a.a.ω l = matrixSymbol Q l) :
    let F z := bilinear a k (φ.sample W i.ε z) (φ.sample W i.ε z)
    Integrable F μ ∧ (∫ z, F z ∂μ) = Difference.shifted φ i.ε a.S Q k := by
  intro F
  have hf : Integrable F μ := by
    have hc : Continuous (fun x => bilinear a k x x) := by fun_prop
    refine ((square_sample φ W i).const_mul ‖bilinear a k‖).mono'
      ((hc.measurable.comp (φ.measurable_sample W i.ε)).aestronglyMeasurable) (.of_forall fun z => ?_)
    exact (((bilinear a k) _).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      ((bilinear a k).le_opNorm _) (norm_nonneg _)).trans_eq (by rw [mul_assoc,sq]))
  have hg (l) : AEStronglyMeasurable (energyTerm a φ W i k l) μ :=
    (measurable_const.mul ((Outer.ξ_measurable φ W i l).norm.pow_const 2)).aestronglyMeasurable
  have hs : HasSum (fun l => ∫ z, energyTerm a φ W i k l z ∂μ) (∫ z, F z ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (energyTerm a φ W i k) hg
      (fun l => .of_forall fun z => ?_)
      (.of_forall fun z => (energy_sum a φ W i k z).summable) ?_
      (.of_forall (energy_sum a φ W i k))
    · exact (Real.norm_of_nonneg (mul_nonneg (short_pos a _).le (sq_nonneg _))).le
    exact hf.congr (.of_forall fun z => (energy_sum a φ W i k z).tsum_eq.symm)
  refine ⟨hf,hs.tsum_eq.symm.trans ?_⟩
  refine tsum_congr fun l => ?_
  have hp := Outer.noise_power φ W i l
  unfold Outer.power at hp
  simp_rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] at hp
  change (∫ z, ‖Outer.ξ φ W i l z‖^2 ∂μ) = _ at hp
  simp only [energyTerm,integral_const_mul,shortAt,hQ,hp]

end Critical.Shield.Method.Vary.Gauge.Gaussian
