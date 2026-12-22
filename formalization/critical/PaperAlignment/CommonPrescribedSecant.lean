import PaperAlignment.CommonPrescribedReadout

/-! A finite secant with a moving principal part.  The unbounded
kinetic change acts on the resolvent at the base point. -/
noncomputable section
namespace Critical.Shield.Prescribed.Exposure
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens Method.Vary.Lens.Annular
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedSecantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {Z : Type} [MeasurableSpace Z] {s δ σ B M t : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (p q : Exposure Z hₐ s δ) (z : Z)
  {v : State}
local notation "a₀" => matrixHeat Gₐ hₐ

theorem finite_gap
    (hk : Lens.principal q.bare.ref = Lens.principal p.bare.ref + t • Lens.jet v) :
    p.resolved z - q.resolved z =
      q.resolved z * (t • p.insertion z v + (q.bare.V z - p.bare.V z) * p.resolved z) := by
  obtain ⟨hp,he⟩ := p.graph_rule z
  obtain ⟨hq,hf⟩ := q.graph_rule z
  have hh : q.graph z - p.graph z =
      t • Lens.jet v + (q.bare.V z - p.bare.V z) * free.G := by
    rw [graph,graph,denominator,denominator,hk,sub_mul,add_mul,add_mul]
    abel
  have hd : Ring.inverse (q.graph z) * (q.graph z - p.graph z) * Ring.inverse (p.graph z) =
      Ring.inverse (p.graph z) - Ring.inverse (q.graph z) := by
    rw [mul_sub,sub_mul,mul_assoc _ (p.graph z),Ring.mul_inverse_cancel _ hp,
      Ring.inverse_mul_cancel _ hq,mul_one,one_mul]
  rw [he,hf,← mul_sub,← hd,hh,insertion]
  simp only [mul_assoc,add_mul,smul_mul_assoc]

def cost (s δ σ B : ℝ) (v : State) (f : UnitTorusL2) (M : ℝ) :=
  Scalar.price (time s) σ f * (time s / δ) *
    (8*‖kinetic v‖ * (1+(1+time s*B)/δ) + M * (time s/δ))

theorem secant_cost (f : UnitTorusL2) (hs : 0 < σ) (ht : t ≠ 0)
    (hk : Lens.principal q.bare.ref = Lens.principal p.bare.ref + t • Lens.jet v)
    (hb : ‖p.bare.V z‖ ≤ B) (hd : ‖q.bare.V z - p.bare.V z‖ ≤ |t| * M) :
    |(q.detector σ f z - p.detector σ f z) / t| ≤ cost s δ σ B v f M := by
  have hδ := p.pos
  have hh := time_pos s
  have h₀ := (norm_nonneg _).trans hb
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hd) (abs_pos.mpr ht)
  let A := 8*‖kinetic v‖ * (1+(1+time s*B)/δ)
  have he : ‖p.insertion z v‖ ≤ A := by
    refine (p.insertion_bound z v).trans ?_
    unfold A
    gcongr
  have hr : ‖q.resolved z - p.resolved z‖ ≤
      time s / δ * (|t| * A + |t| * M*(time s/δ)) := by
    rw [norm_sub_rev,p.finite_gap q z hk]
    refine (norm_mul_le _ _).trans (mul_le_mul (q.bound _) ?_ (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_smul_le t (p.insertion z v)).trans (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    · exact (norm_mul_le _ _).trans (mul_le_mul hd (p.bound _) (norm_nonneg _) (by positivity))
  rw [abs_div,div_le_iff₀ (abs_pos.mpr ht)]
  refine (q.output_difference p f hs z z).trans ?_
  have hF := factor_norm a₀ s
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul hF hr (norm_nonneg _) (by positivity))) hF
      (norm_nonneg _) (by unfold A; positivity))) (by positivity)).trans_eq ?_
  unfold cost Scalar.price A
  ring

#print axioms secant_cost
end Critical.Shield.Prescribed.Exposure
