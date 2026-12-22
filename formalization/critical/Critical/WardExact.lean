import Critical.WardRaw

/-! The mean and the variance in the finite approximation are
integrals of the same, uncentered cubic random variable. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
open Wick

theorem Wick.Corr.int_sq {A : Ω → ℂ} {a : ℝ} (h : Corr μ A A a) :
    Integrable (fun x => ‖A x‖^2) μ := by
  refine h.int.norm.congr ?_
  filter_upwards with x
  simp only [norm_mul,Complex.norm_conj,sq]

theorem cubic_int {g q : ℝ} (hg : g^2=q) (c : ℝ) (s : Finset I) :
    Integrable (fun x => ‖cubicApprox φ W i Q τ g q c s x‖^2) μ := by
  have hi := (Wick.gram_int (s ×ˢ s) (cubicWeight Q τ) _ (Wick.triple_integrable φ W i)).1
  obtain ⟨_,_,_,hh⟩ := variance_expansion (unit_corr φ W i)
    (second_moment (Q := Q) (τ := τ) φ W i s) (Corr.of_diag hi rfl)
    (unit_cubic φ W i s) (unit_quadratic φ W i s) (cubic_quadratic φ W i s)
    hg (-2*greenAt Q τ 0*(c-1))
  exact hh.int_sq

theorem raw_center (g q c : ℝ) (s : Finset I) (x : Ω) :
    cubicRaw φ W i Q τ g q c s x - (∫ z, cubicRaw φ W i Q τ g q c s z ∂μ) =
      cubicApprox φ W i Q τ g q c s x := by
  rw [(raw_mean φ W i g q c s).2,raw_expansion,add_sub_cancel_right]

theorem raw_variance (g q c : ℝ) (s : Finset I) :
    (∫ x, ‖cubicRaw φ W i Q τ g q c s x -
        (∫ z, cubicRaw φ W i Q τ g q c s z ∂μ)‖^2 ∂μ) =
      varianceActual φ W i Q τ g q c s := by
  simp_rw [raw_center]
  rfl

theorem raw_scalar (p : TwoLoop.Endpoint) (g c : ℝ) (s : Finset I) :
    p.microscopicSquare *
      (∫ x, cubicRaw φ W i Q p.microscopicSquare g p.q c s x ∂μ).re =
      meanPoly φ W i p Q c s := by
  rw [(raw_mean φ W i g p.q c s).2,Complex.ofReal_re]
  rfl

end Critical.Trajectory.FirstContact.Outer
