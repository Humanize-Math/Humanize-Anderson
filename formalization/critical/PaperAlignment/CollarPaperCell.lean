import PaperAlignment.CollarReadyPair
import Critical.CollarCoordinate

/-! The cell displacement in physical units. The torus has the max metric,
so the closed ball used to translate the noise is a periodic cube. -/
noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open ShortTest.ShortAt (cellProject)
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {q : Radius} {E : Set UnitTorus} {k D t σ r g x : ℝ} {P W : UnitTorusOperator}

variable {φ : UnitTorusMollifier} {ε w ρ : ℝ} {z : UnitTorus}
  {hε : 0 < ε} (d : Response φ hε z ρ w)

theorem periodic_cube (y : UnitTorus) (a : ℝ) :
    Metric.closedBall y a = Set.pi Set.univ (fun i => Metric.closedBall (y i) a) :=
  _root_.closedBall_pi' _ _

theorem displaced_action (u : UnitTorusDomain) :
    add ((r:ℂ) • pencil b ω d.P (g/w^2) 0 x) W u =
      (r:ℂ) • b.A ω u -
        ((x*g/(w^2/r):ℝ):ℂ) • torusMultiplication (complexify d.d) u + W u := by
  change (r:ℂ) • pencil b ω d.P (g/w^2) 0 x u + W u = _
  rw [shift_apply, bare_cell_base,smul_sub,smul_smul,
    ← ContinuousLinearMap.mul_apply,d.product,← Complex.ofReal_mul]
  rw [show r*(x*(g/w^2)) = x*g/(w^2/r) by rw [div_div_eq_mul_div];ring]

theorem square_root_entry (u : UnitTorusL2) :
    localQ b ω d.P g (w^2) r W x u =
      (w^2/r)⁻¹ • (d.P (scaled b ω d.P g (w^2) r W x (d.P u))) := by
  rw [localQ,d.self]
  rfl

structure Damping (W : UnitTorusOperator) (σ : ℝ) : Prop where
  parts : ∃ J Λ : UnitTorusOperator, W = J - Complex.I • Λ ∧ J.adjoint = J ∧ Λ.adjoint = Λ ∧
    (∀ u, J (unitTorusL2Conjugation u) = unitTorusL2Conjugation (J u)) ∧
    (∀ u, Λ (unitTorusL2Conjugation u) = unitTorusL2Conjugation (Λ u)) ∧
    (∀ u : UnitTorusL2, σ * ‖u‖^2 ≤ (⟪Λ u,u⟫_ℂ).re) ∧ ‖J‖ + ‖Λ‖ ≤ 3

theorem Damping.bounds (h : Damping W σ) : Dissipative W σ ∧ RealShift W ∧ ‖W‖ ≤ 3 := by
  obtain ⟨J,Λ,rfl,hj,hl,hJ,hΛ,hσ,hn⟩ := h.parts
  refine ⟨dissipative_of_parts hj hσ,shift_of_real_parts hj hl hJ hΛ,(norm_sub_le _ _).trans ?_⟩
  have hi := _root_.norm_smul Complex.I Λ
  rw [Complex.norm_I,one_mul] at hi
  exact (add_le_add le_rfl hi.le).trans hn

#print axioms displaced_action
#print axioms Damping.bounds
end Critical.Collar.Units
