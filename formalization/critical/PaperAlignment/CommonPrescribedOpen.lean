import PaperAlignment.CommonPrescribedRay
import PaperAlignment.AnchorMass

/-! The two-sided n⁻⁴ neighbourhood implies the open matrix condition.
The normalized parameter at the prescribed reference is used for
the strict coupling bounds. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedOpenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P
open Method

theorem strength_open {i : Cutoff} (hG : matrixCube Gₐ (1/128))
    (hx : |i.y*Real.sqrt Gₐ.det/i.length - 1| ≤ 1/4) :
    i.strength ∈ Ioo Real.pi (2*Real.pi) := by
  let V : KineticMatrix := Gₐ - 1
  have hi := i.length_pos
  have hv : ∀ a b, |V a b| ≤ 1/128 := hG
  have hd := TwoLoop.Endpoint.sqrt_det_remainder (V:=V) (by norm_num) (by norm_num) hv
  rw [show 1 + V = Gₐ by unfold V; abel] at hd
  have htr : |V.trace| ≤ 4*(1/128) := by
    rw [Matrix.trace]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun j _ => hv j j)).trans_eq ?_)
    norm_num
  have hl : 3/4 ≤ Real.sqrt Gₐ.det := by linarith only [abs_le.mp hd,abs_le.mp htr]
  have hu : Real.sqrt Gₐ.det ≤ 5/4 := by linarith only [abs_le.mp hd,abs_le.mp htr]
  have hy : 0 ≤ i.y := by rw [i.reciprocal]; positivity
  obtain ⟨hl',hu'⟩ := abs_le.mp hx
  have hl'' := (le_div_iff₀ i.length_pos).mp (le_sub_iff_add_le.mp hl')
  have hu'' := (div_le_iff₀ i.length_pos).mp (sub_le_iff_le_add.mp hu')
  have hlo : i.length / 2 < i.y := by
    linarith only [hl'',mul_le_mul_of_nonneg_left hu hy,hi]
  have hhi : i.y < 2*i.length := by
    linarith only [hu'',mul_le_mul_of_nonneg_left hl hy,hi]
  rw [Cutoff.y,div_lt_iff₀ (sq_pos_of_pos i.coupling_pos)] at hhi
  rw [Cutoff.y,lt_div_iff₀ (sq_pos_of_pos i.coupling_pos)] at hlo
  constructor
  · apply (sq_lt_sq₀ Real.pi_pos.le i.coupling_pos.le).mp
    apply lt_of_mul_lt_mul_left _ hi.le
    linarith only [hhi]
  apply (sq_lt_sq₀ i.coupling_pos.le (by positivity : 0 ≤ 2*Real.pi)).mp
  apply lt_of_mul_lt_mul_left _ hi.le
  linarith only [hlo]

theorem near_matrix (hn : 4 ≤ n) (hG : matrixCube Gₐ (1/128))
    (hx : ∀ i j, |G x i j - Gₐ i j| ≤ (n^4)⁻¹) : ‖kinetic x‖ < 1/16 := by
  have h4 : (n^4)⁻¹ ≤ 1/256 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show (256:ℝ) = 4^4 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hn 4))
  have he : ‖kinetic x‖ ≤ 1/64 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/64)).mpr
    intro k
    let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
    obtain ⟨⟨⟨i,j⟩,hij⟩,hk⟩ := e.surjective k
    have hu : i ≤ j := hij
    have hf : Trajectory.Body.index i j = k := by
      unfold Trajectory.Body.index
      simp only [min_eq_left hu,max_eq_right hu]
      exact hk
    have hm := (abs_sub_le (G x i j) (Gₐ i j) ((1:KineticMatrix) i j)).trans
      (add_le_add ((hx i j).trans h4) (hG i j))
    rw [G,Matrix.of_apply,add_sub_cancel_left,hf] at hm
    rw [Real.norm_eq_abs]
    exact hm.trans (by norm_num)
  exact he.trans_lt (by norm_num)

#print axioms near_matrix
#print axioms strength_open
end Critical.Shield.Prescribed
