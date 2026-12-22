import Critical.TensorBase
import Critical.RandomGreen
import Critical.RandomInverse

/-! Scale cutoff for a general principal symbol at a recorded point. -/
noncomputable section
namespace Critical.Modes.Sample
open PAM4D FixedMass Readout MeasureTheory Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type*} [MeasurableSpace Z] (d : Sample Z) {g N : ℝ}

/-- The event concerns only the bounded term and the constant coordinate. -/
def bad (N : ℝ) : Set (Z × ℝ) :=
  {x | Real.exp (6*N)/4 < ‖d.V x.1‖ ∨ Real.exp (6*N)/4 < |x.2|}

private def auxiliary : RandomPrincipal (fun z =>
    bareDomainOperator 1 + (d.V z).toLinearMap.comp UnitTorusDomain.subtype) where
  c := 1
  pos := zero_lt_one
  V := d.V
  measurable_apply := d.meas
  lowerOrder z u := by rw [Complex.ofReal_one,one_smul]; rfl

theorem bad_measurable (N : ℝ) : MeasurableSet (d.bad N) :=
  measurable_clip d.auxiliary N

theorem rare (P : ProbabilityMeasure Z) {a C : ℝ} (hN : 1 ≤ N) (ha : a+1 ≤ N)
    (hV : (P : Measure Z).real {z | Real.exp (6*N)/4 < ‖d.V z‖} ≤ (C-1)*Real.exp (-a*N)) :
    (normalProduct P : Measure (Z × ℝ)).real (d.bad N) ≤ C*Real.exp (-a*N) := by
  simpa only [sub_add_cancel] using clipping d.auxiliary P hN ha hV

theorem kinetic (hg : 0 < g) (hg' : g ≤ 1) (x : Z × ℝ) (hx : x ∉ d.bad N)
    (u : UnitTorusDomain) :
    ‖shifted d.A g x u - torusFreeGenerator 1 u‖ ≤
      ‖torusFreeGenerator 1 u‖/2 + Real.exp (6*N)*‖(u : UnitTorusL2)‖ := by
  have hv : ‖d.V x.1‖ ≤ Real.exp (6*N)/4 := le_of_not_gt fun h => hx (Or.inl h)
  have hr : |x.2| ≤ Real.exp (6*N)/4 := le_of_not_gt fun h => hx (Or.inr h)
  have he : shifted d.A g x u - torusFreeGenerator 1 u =
      (d.ref.D u - torusFreeGenerator 1 u) +
        (d.V x.1 u - ((g*x.2:ℝ):ℂ) • (u : UnitTorusL2)) := by
    rw [shifted_apply,d.apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (d.ref.near _) ((norm_sub_le _ _).trans ?_))
  have hgr : |g*x.2| ≤ Real.exp (6*N)/4 := by
    rw [abs_mul,abs_of_pos hg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hg').trans hr
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add ((d.V x.1).le_opNorm _) le_rfl).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hv,hgr,Real.exp_pos (6*N)]) (norm_nonneg _)

end Critical.Modes.Sample
