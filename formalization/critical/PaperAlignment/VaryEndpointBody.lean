import PaperAlignment.VaryEndpointWindow
import Critical.StripBalance
import Critical.StripPhysical

/-! Enter the physical ODE coordinates with all ten nonzero matrix
entries retained. The bounded record has exactly the original law. -/
noncomputable section
namespace Critical.VaryEndpoint.Frame
open PAM4D FixedMass MeasureTheory Modes Filter Topology Trajectory
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

variable (p : Frame) {c : ℝ}

def body (c : ℝ) : Body := (c,p.g,Chart.entries p.G)

theorem body_cont : Continuous p.body := by unfold body; fun_prop

theorem body_one (h : p.G = 1) (c : ℝ) : p.body c = Body.entry p.i c := by
  have he : Chart.entries p.G = 0 := by funext k; simp [h,Chart.entries]
  rw [body,he]
  rfl

theorem body_matrix (c : ℝ) : Body.G (p.body c) = p.G := by
  ext i j
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
  let a : Record.Upper := ⟨(min i j,max i j),min_le_max⟩
  change (1:KineticMatrix) i j + (p.G (e.symm (e a)).1.1 (e.symm (e a)).1.2 -
    (1:KineticMatrix) (e.symm (e a)).1.1 (e.symm (e a)).1.2) = _
  rw [e.symm_apply_apply]
  rcases le_total i j with hij | hji
  · simp [a,min_eq_left hij,max_eq_right hij,Matrix.one_apply]
  · simp [a,min_eq_right hji,max_eq_left hji,p.symm j i,Matrix.one_apply,
      eq_comm (a := j) (b := i)]

theorem body_norm {R : ℝ} (h : matrixCube p.G R) (c : ℝ) :
    ‖Body.kinetic (p.body c)‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonempty]
  intro k
  let a := (Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)).symm k
  rw [Real.norm_eq_abs]
  exact h a.1.1 a.1.2

theorem body_clock (c : ℝ) : Body.clock (p.body c) = clock p.i p.G := by
  rw [Body.clock,body_matrix,clock,p.i.reciprocal,inv_pow,div_eq_mul_inv]
  rfl

theorem inside (h : |c| ≤ 2*Real.exp (2*p.i.length)) :
    Body.Inside p.i.length (p.body c) :=
  ⟨(Body.entry_inside p.band h).strength,h,p.body_norm p.cube _⟩

theorem cut (hc : Body.Inside p.i.length (p.body c)) :
    (Body.record p.i.length_pos (p.body c)).i = p.i := by
  rw [Body.exact_record _ _ hc]
  change Body.cut (p.body c) p.i.length_pos hc = p.i
  suffices ∀ a b : Cutoff, a.ε = b.ε → a.strength = b.strength → a = b from
    this _ _ (Body.entry_scale p.i) (Body.entry_strength (c := c) p.i)
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ rfl rfl
  rfl

theorem record_law {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hc : Body.Inside p.i.length (p.body c)) :
    (Body.record p.i.length_pos (p.body c)).law φ W = p.law φ W c := by
  let q := Body.record p.i.length_pos (p.body c)
  have he : q.i = p.i := p.cut hc
  have hg : q.G = p.G := (Body.values p.i.length_pos _ hc).2.2.trans (p.body_matrix c)
  have hm : q.c = c := (Body.values p.i.length_pos _ hc).1
  have hop (f : FieldSample) : q.operator f = (p.point c).operator f := by
    ext v : 1
    rw [Record.Point.operator_apply,Record.Point.operator_apply]
    have hk : q.kinetic.D = (p.point c).kinetic.D := by
      ext w : 1
      apply (torusOperatorFourierBasis 1).repr.injective
      ext k
      rw [Record.Point.kinetic,Record.Point.kinetic,matrixKinetic_repr,
        matrixKinetic_repr,hg]
      rfl
    rw [hk,hm,Record.Point.g,he]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  rw [← p.law_eq φ W c]
  apply Eq.symm
  apply q.law_of_inverse φ W (R := p.value φ W c)
  filter_upwards [p.inverse_valid φ W c] with x hx
  rw [he,hop]
  exact hx

theorem body_balanced {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hG : matrixCube p.G (4*D/p.i.length)) (c : ℝ) :
    Body.Balanced (couplingClock (clock p.i p.G) - p.i.length) D δ p.i.length p.i.length
      (p.body c) := by
  refine ⟨p.body_norm hG _,?_⟩
  have hp := Body.clockCost_pos hD hδ
  have hn := p.i.length_pos
  rw [Body.deviation,body_clock,sub_self,abs_zero]
  positivity

end Critical.VaryEndpoint.Frame
