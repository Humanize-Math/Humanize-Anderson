import Critical.SeedLow
import Critical.StayCell

/-! Local weights of the low eigenmodes of a sampled insertion layer.
The finite spectral cutoff varies with the sample. Extend each summand
by zero outside its measurable sublevel event, then sum over ℕ. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Filter
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Z : Type} [MeasurableSpace Z]

def weight (E : Set UnitTorus) (A δ t : ℝ) (d : Sample Z) (ω : Z) :=
  A * (TraceOverlap.square E (d.damped ω) (Real.sqrt (t/2)) (d.basis ω)
    (low d ω δ t) + Real.sqrt (t/2)^4)

private theorem measurable_partial_sum (J : Z → Finset ℕ)
    (hm : ∀ j, MeasurableSet {ω | j ∈ J ω}) (F : ℕ → Z → ℝ)
    (hF : ∀ j, Measurable (F j)) :
    Measurable (fun ω => ∑ j ∈ J ω, F j ω) := by
  let G (j : ℕ) := {ω | j ∈ J ω}.indicator (F j)
  have hg (j : ℕ) : Measurable (G j) := (hF j).indicator (hm j)
  have hs (ω : Z) : HasSum (fun j => G j ω) (∑ j ∈ J ω, F j ω) := by
    have he : (∑ j ∈ J ω, G j ω) = ∑ j ∈ J ω, F j ω :=
      Finset.sum_congr rfl fun j hj => Set.indicator_of_mem
        (show ω ∈ {z | j ∈ J z} from hj) (F j)
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun j hj =>
      Set.indicator_of_not_mem (show ω ∉ {z | j ∈ J z} from hj) (F j)
  exact measurable_of_tendsto_metrizable' (f := fun s : Finset ℕ => fun ω => ∑ j ∈ s, G j ω)
    atTop (fun s => Finset.measurable_sum s (fun j _ => hg j))
    (tendsto_pi_nhds.mpr hs)

theorem basis_measurable (d : Sample Z) (j : ℕ) :
    Measurable (fun ω => d.basis ω j) := by
  simp only [Sample.basis,Source.basis_apply,Equiv.refl_apply]
  exact measurable_vector d.resolver.mr d.resolver.source j

private theorem damped_mode (d : Sample Z) (j : ℕ) :
    Measurable (fun ω => d.damped ω (d.basis ω j)) := by
  letI := separableSpace_unitTorusL2
  simp_rw [d.diag]
  exact ((Complex.continuous_ofReal.measurable.comp (d.mt j)).sub measurable_const).inv.smul
    (basis_measurable d j)

theorem weight_measurable (E : Set UnitTorus) (hE : MeasurableSet E)
    (A δ : ℝ) {t : ℝ} (ht : 0 < t) (d : Sample Z) :
    Measurable (weight E A δ t d) := by
  have hm := (Trajectory.FirstContact.Cell.mass_continuous hE).measurable
  let F (j : ℕ) (ω : Z) := TraceOverlap.mass E (d.damped ω (d.basis ω j)) +
    Real.sqrt (t/2)^4 * TraceOverlap.mass E (d.basis ω j)
  have hf (j : ℕ) : Measurable (F j) :=
    (hm.comp (damped_mode d j)).add ((hm.comp (basis_measurable d j)).const_mul _)
  have hs := measurable_partial_sum (fun ω => low d ω δ t) (mem_low_measurable d δ ht) F hf
  exact (hs.add_const (Real.sqrt (t/2)^4)).const_mul A

theorem weight_nonneg (E : Set UnitTorus) {A : ℝ} (ha : 0 ≤ A) (δ t : ℝ)
    (d : Sample Z) (ω : Z) : 0 ≤ weight E A δ t d ω := by
  have hm (v : UnitTorusL2) : 0 ≤ TraceOverlap.mass E v :=
    integral_nonneg fun _ => sq_nonneg _
  have hp := pow_nonneg (Real.sqrt_nonneg (t/2)) 4
  exact mul_nonneg ha (add_nonneg (Finset.sum_nonneg fun _ _ =>
    add_nonneg (hm _) (mul_nonneg hp (hm _))) hp)

end Critical.Seed

