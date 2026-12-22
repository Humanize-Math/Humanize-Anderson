import Critical.MaskedLift

/-!
# Single-site input for the physical readout

In units of d, the radius is w/d and the damping is z². The estimates
below restore d² for a single resolvent and charge the collar and local
overlap bounds separately. The input is the site comparison, including
an error for each site, before summation over the layer.
-/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory Modes ProbabilityTheory Finset ExtraLift
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {b : Activation r}
    {i n : ℕ} {a : ActiveRadius s.β (scale i)} {B : Cells.Mask n → ℝ} {t : ℝ}

/-- The factor d² outside the collar is the return to physical units. -/
def siteFactor (b : Activation r) (i : ℕ) (a : ActiveRadius s.β (scale i))
    (W : Operator) (U : ℝ) :=
  U * (scale i)^b.p * (1 + ‖W‖ * ((s.z i)^2)⁻¹)^3 *
    ((a.w / s.d i)^2)⁻¹ * (s.d i)^2

/-- All local masses use the prescribed constant test function and
the reference for the refreshed mask. -/
structure MaskedCell (b : Activation r) (i : ℕ) (a : ActiveRadius s.β (scale i))
    {n : ℕ} (B : Cells.Mask n → ℝ) (t : ℝ) where
  S : Type
  T : Type
  [spaceS : MeasurableSpace S]
  [spaceT : MeasurableSpace T]
  η : ProbabilityMeasure S
  ξ : ProbabilityMeasure T
  D : Fin n → Set S
  refresh : Fin n → S → T
  activation : ∀ l, MeasurableSet (D l)
  measurable : ∀ l, Measurable (refresh l)
  law : ∀ l, (η : Measure S).map (refresh l) = (ξ : Measure T)
  independent : ∀ l,
    IndepFun ((D l).indicator (fun _ => (1:ℝ))) (refresh l) (η : Measure S)
  probability : ∀ l, (η : Measure S).real (D l) ≤ a.p
  E : Fin n → Set UnitTorus
  M : ℝ
  nonnegative : 0 ≤ M
  regions : ∀ l, MeasurableSet (E l)
  multiplicity : ∀ x, ∑ l, (E l).indicator (fun _ => (1:ℝ)) x ≤ M
  W : Operator
  R : T → Operator
  U : ℝ
  norm : ‖W‖ ≤ 3
  nonneg : 0 ≤ U
  allowance : 704 * U * M ≤ b.C
  inverse : ∀ z, ‖R z‖ ≤ ((s.z i)^2)⁻¹
  weight_measurable : ∀ l, Measurable (fun z =>
    localSq (E l) (s.data i).e W (R z) (a.w/s.d i))
  count : (n : ℝ) ≤ Real.exp (5*a.n)
  single : ∀ l, Nonempty (Site η (Cells.mean (Cells.difference B l) t)
    (fun z => (D l).indicator (fun _ => (1:ℝ)) z *
      localSq (E l) (s.data i).e W (R (refresh l z)) (a.w/s.d i))
    (siteFactor b i a W U) (Real.exp (-b.K*scale i - 5*a.n)))

namespace MaskedCell

private theorem damping_le (s : Schedule c) (i : ℕ) : (s.z i)^2 ≤ 1 := by
  have hh : s.z i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.positive.le)
      (scale_pos i).le)
  exact pow_le_one₀ (s.hz i).le hh

variable (q : MaskedCell b i a B t)

theorem nonneg_factor : 0 ≤ siteFactor b i a q.W q.U := by
  have := scale_pos i
  have := q.nonneg
  unfold siteFactor
  positivity

theorem physical_bound :
    siteFactor b i a q.W q.U * (a.p * cap q.M ((s.z i)^2) (a.w/s.d i) q.W) ≤
      b.coefficient i * (a.w^2)⁻¹ * a.p := by
  have hz := sq_pos_of_pos (s.hz i)
  have hw := a.radius.1
  have hd := s.hd i
  have hN := scale_pos i
  have hU := q.nonneg
  have hM := q.nonnegative
  have hp := a.probability.1
  have hv : a.w / s.d i ≤ 1 := (div_le_one hd).mpr a.radius.2
  have hc := cap_le q.nonnegative hz (damping_le s i) (by positivity) hv q.norm
  have hH : 1 + ‖q.W‖ * ((s.z i)^2)⁻¹ ≤ 4*((s.z i)^2)⁻¹ := by
    have hu := (one_le_inv₀ hz).mpr (damping_le s i)
    have hW := mul_le_mul_of_nonneg_right q.norm (inv_nonneg.mpr hz.le)
    linarith only [hu,hW]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hp)
    q.nonneg_factor).trans ?_
  unfold siteFactor
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hH 3) (by positivity)) (by positivity))
    (by positivity)) (by positivity)).trans ?_
  calc
    _ = 704*q.U*q.M * (scale i)^b.p * ((s.z i)^10)⁻¹ * (s.d i)^4 *
          (a.w^2)⁻¹ * a.p := by
      simp only [div_pow,inv_div]
      simp only [div_eq_mul_inv,← inv_pow]
      ring
    _ ≤ _ := by
      unfold Activation.coefficient
      gcongr
      exact q.allowance

include q in
theorem error : (∑ _l : Fin n, Real.exp (-b.K*scale i - 5*a.n)) ≤
    Real.exp (-b.K*scale i) := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right q.count (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← add_sub_assoc,add_sub_cancel_left]

def level : Level B t (b.coefficient i * (a.w^2)⁻¹ * a.p + Real.exp (-b.K*scale i)) where
  S := q.S
  T := q.T
  spaceS := q.spaceS
  spaceT := q.spaceT
  η := q.η
  ξ := q.ξ
  D := q.D
  refresh := q.refresh
  p := a.p
  activation := q.activation
  measurable := q.measurable
  law := q.law
  independent := q.independent
  positive := a.probability.1
  probability := q.probability
  E := q.E
  M := q.M
  nonnegative := q.nonnegative
  regions := q.regions
  multiplicity := q.multiplicity
  f := (s.data i).e
  W := q.W
  R := q.R
  v := a.w/s.d i
  σ := (s.z i)^2
  A := siteFactor b i a q.W q.U
  err _ := Real.exp (-b.K*scale i - 5*a.n)
  norm := (s.data i).unit.le
  damping := sq_pos_of_pos (s.hz i)
  size := q.nonneg_factor
  inverse := q.inverse
  weight_measurable := q.weight_measurable
  single := q.single
  total := add_le_add q.physical_bound q.error

end MaskedCell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    {A : Ω → Hamiltonian} {N C β : ℝ} {p : Insertions (μ : Measure Ω) A N C β}
    {m j k : ℕ}

theorem MaskedLift.of_cells (hc : p.loss.K * N ≤ b.C * scale i)
    (h : ∀ l, m ≤ l → l < p.k → ∃ a : ActiveRadius s.β (scale i),
      ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (MaskedCell b i a (maskedMean s i μ p l j k) t)) :
    Nonempty (MaskedLift b i μ p m j k) := by
  apply MaskedLift.of_radius hc
  intro l hl hh
  obtain ⟨a,ha⟩ := h l hl hh
  exact ⟨a,fun t ht => ⟨(ha t ht).some.level⟩⟩

end Critical.Readout
