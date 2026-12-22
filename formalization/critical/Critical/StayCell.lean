import Critical.ExtraLift
import Critical.NodeActivation
import FixedMass.ScreeningMultiplication

/-!
# Single-site scalar costs for T:lift

At the scalar damping g⁵ the heat damping is g^(5/4) P². Normalizing the
fixed vector permits the common overlap estimate. Only the action of the
refreshed inverse on that vector has to be measurable. The one-ball
probability is kept until the sum over insertion radii.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory ProbabilityTheory Finset Readout ExtraLift
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

namespace Cell

def probe (f : UnitTorusL2) : UnitTorusL2 := ((max 1 ‖f‖)⁻¹ : ℝ) • f

theorem probe_bound (f : UnitTorusL2) : ‖probe f‖ ≤ 1 := by
  have hm : 0 < max 1 ‖f‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [probe,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),inv_mul_eq_div,
    div_le_one hm]
  exact le_max_right _ _

def damping (P : UnitTorusOperator) (g : ℝ) : UnitTorusOperator :=
  ((g^(5/4:ℝ) : ℝ) : ℂ) • (P*P)

theorem damping_bound {P : UnitTorusOperator} {g : ℝ} (hg : 0 < g) (hu : g ≤ 1)
    (hp : ‖P‖ ≤ 1) : ‖damping P g‖ ≤ 3 := by
  refine (norm_smul_le ((g^(5/4:ℝ) : ℝ) : ℂ) (P*P)).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hg.le _)]
  have h := (norm_mul_le P P).trans (mul_le_mul hp hp (norm_nonneg _) zero_le_one)
  exact (mul_le_mul (Real.rpow_le_one hg.le hu (by norm_num : (0:ℝ) ≤ 5/4))
    h (norm_nonneg _) zero_le_one).trans (by norm_num)

/-- A local mass is the squared L² norm after multiplication by the
indicator of the spatial region. -/
theorem mass_continuous {E : Set UnitTorus} (hE : MeasurableSet E) :
    Continuous (TraceOverlap.mass E) := by
  let a := E.indicator (fun _ => (1:ℂ))
  have hm : AEStronglyMeasurable a (volume : Measure UnitTorus) :=
    (measurable_const.indicator hE).aestronglyMeasurable
  have hb : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ 1 := by
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ E <;> simp [a,hx]
  let R := boundedTorusMultiplication hm hb
  have he : TraceOverlap.mass E = fun u => ‖R u‖^2 := by
    funext u
    rw [TraceOverlap.mass,← complexL2_integral_norm_sq,← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [boundedTorusMultiplication_coe hm hb u] with x hx
    change E.indicator (fun y => ‖u y‖^2) x = ‖boundedTorusMultiplication hm hb u x‖^2
    rw [hx]
    by_cases hy : x ∈ E <;> simp [a,hy]
  rw [he]
  exact R.continuous.norm.pow 2

theorem local_measurable {T : Type} [MeasurableSpace T] {E : Set UnitTorus}
    (hE : MeasurableSet E) {f : UnitTorusL2} (W : UnitTorusOperator) (v : ℝ)
    {R : T → UnitTorusOperator} (hr : Measurable (fun z => R z f)) :
    Measurable (fun z => localSq E f W (R z) v) := by
  have hm := (mass_continuous hE).measurable
  exact (hm.comp hr).add (measurable_const.mul (measurable_const.add
    (hm.comp (W.continuous.measurable.comp hr))))

end Cell

/-- Single-site hypotheses with a common refreshed reference and a
uniform overlap bound. The cost U includes the normalization of f. -/
structure Cell {n : ℕ} (B : Cells.Mask n → ℝ) (t : ℝ) (f : UnitTorusL2) (g K δ N : ℝ) where
  a : ActiveRadius δ N
  S : Type
  T : Type
  [spaceS : MeasurableSpace S]
  [spaceT : MeasurableSpace T]
  η : ProbabilityMeasure S
  ξ : ProbabilityMeasure T
  D : Fin n → Set S
  refresh : Fin n → S → T
  activation : ∀ i, MeasurableSet (D i)
  measurable : ∀ i, Measurable (refresh i)
  law : ∀ i, (η : Measure S).map (refresh i) = (ξ : Measure T)
  independent : ∀ i,
    IndepFun ((D i).indicator (fun _ => (1:ℝ))) (refresh i) (η : Measure S)
  probability : ∀ i, (η : Measure S).real (D i) ≤ a.p
  E : Fin n → Set UnitTorus
  M : ℝ
  nonnegative : 0 ≤ M
  regions : ∀ i, MeasurableSet (E i)
  multiplicity : ∀ x, ∑ i, (E i).indicator (fun _ => (1:ℝ)) x ≤ M
  P : UnitTorusOperator
  R : T → UnitTorusOperator
  U : ℝ
  norm : ‖P‖ ≤ 1
  nonneg : 0 ≤ U
  allowance : 11*U*M*((g^5)⁻¹)^2 ≤ K*N^K
  inverse : ∀ z, ‖R z‖ ≤ (g^5)⁻¹
  vector : Measurable (fun z => R z (Cell.probe f))
  count : (n : ℝ) ≤ Real.exp (5*a.n)
  single : ∀ i, Nonempty (Site η (Cells.mean (Cells.difference B i) t)
    (fun z => (D i).indicator (fun _ => (1:ℝ)) z *
      localSq (E i) (Cell.probe f) (Cell.damping P g) (R (refresh i z)) a.w)
    (U*(a.w^2)⁻¹) (Real.exp (-7*a.n)))

namespace Cell
variable {n : ℕ} {B : Cells.Mask n → ℝ} {t g K δ N : ℝ} {f : UnitTorusL2}
  (q : Cell B t f g K δ N)

theorem main_bound (hg : 0 < g) (hu : g ≤ 1) (hk : 0 < K) (hd : 0 < δ) (hn : 4 ≤ N) :
    q.U*(q.a.w^2)⁻¹ * (q.a.p * cap q.M (g^5) q.a.w (damping q.P g)) ≤
      K*N^K*(q.a.w^2)⁻¹*q.a.p := by
  have hN : 0 < N := by linarith only [hn]
  have hw := q.a.radius.1
  have hw' : q.a.w ≤ 1 := by
    refine q.a.radius.2.trans (Real.exp_le_one_iff.mpr ?_)
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hd.le hN.le)
  have hp := q.a.probability.1
  have hU := q.nonneg
  have hc := cap_le q.nonnegative (pow_pos hg 5) (pow_le_one₀ hg.le hu) hw.le hw'
    (damping_bound hg hu q.norm)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hp)
    (by positivity : 0 ≤ q.U*(q.a.w^2)⁻¹)).trans ?_
  calc
    _ = (11*q.U*q.M*((g^5)⁻¹)^2) * ((q.a.w^2)⁻¹*q.a.p) := by ring
    _ ≤ (K*N^K) * ((q.a.w^2)⁻¹*q.a.p) :=
      mul_le_mul q.allowance le_rfl (by positivity) (by positivity)
    _ = _ := by ring

theorem error (hn : 4 ≤ N) : (∑ _i : Fin n, Real.exp (-7*q.a.n)) ≤ Real.exp (-N) := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right q.count (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hn,q.a.block.1]

def data (hg : 0 < g) (hu : g ≤ 1) (hk : 0 < K) (hd : 0 < δ) (hn : 4 ≤ N) :
    Level B t (K*N^K*(q.a.w^2)⁻¹*q.a.p + Real.exp (-N)) where
  S := q.S
  T := q.T
  spaceS := q.spaceS
  spaceT := q.spaceT
  η := q.η
  ξ := q.ξ
  D := q.D
  refresh := q.refresh
  p := q.a.p
  activation := q.activation
  measurable := q.measurable
  law := q.law
  independent := q.independent
  positive := q.a.probability.1
  probability := q.probability
  E := q.E
  M := q.M
  nonnegative := q.nonnegative
  regions := q.regions
  multiplicity := q.multiplicity
  f := probe f
  W := damping q.P g
  R := q.R
  v := q.a.w
  σ := g^5
  A := q.U*(q.a.w^2)⁻¹
  err _ := Real.exp (-7*q.a.n)
  norm := probe_bound f
  damping := pow_pos hg 5
  size := mul_nonneg q.nonneg (inv_nonneg.mpr (sq_nonneg _))
  inverse := q.inverse
  weight_measurable i := by
    letI := q.spaceT
    exact local_measurable (q.regions i) (damping q.P g) q.a.w q.vector
  single := q.single
  total := add_le_add (q.main_bound hg hu hk hd hn) (q.error hn)

theorem level (hg : 0 < g) (hu : g ≤ 1) (hk : 0 < K) (hd : 0 < δ) (hn : 4 ≤ N) :
    Nonempty (Level B t (K*N^K*(q.a.w^2)⁻¹*q.a.p + Real.exp (-N))) :=
  ⟨q.data hg hu hk hd hn⟩

end Cell
end Critical.Trajectory.FirstContact

