import Critical.ModulationVector

/-! Pairing two second differences costs two powers of the radius. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modPairTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

def Majorized (P : ProbabilityMeasure Ω) (w : Ω → ℂ) (A : ℝ) :=
  ∃ a : Ω → ℝ, Integrable a (P : Measure Ω) ∧ (∫ z, a z ∂(P : Measure Ω)) ≤ A ∧
    ∀ z, ‖w z‖ ≤ a z

variable {u v w : Ω → ℂ}

theorem Majorized.integral (h : Majorized P u A) : ‖∫ z, u z ∂μ‖ ≤ A := by
  obtain ⟨a,hi,hb,hu⟩ := h
  exact (norm_integral_le_of_norm_le hi (.of_forall hu)).trans hb

theorem Majorized.combine (h : Majorized P u A) (k : Majorized P v B)
    (hw : ∀ z, ‖w z‖ ≤ ‖u z‖+‖v z‖) : Majorized P w (A+B) := by
  obtain ⟨a,hi,ha,hu⟩ := h
  obtain ⟨b,hj,hb,hv⟩ := k
  refine ⟨fun z => a z+b z,hi.add hj,?_,fun z => (hw z).trans (add_le_add (hu z) (hv z))⟩
  rw [integral_add hi hj]
  exact add_le_add ha hb

theorem Majorized.add (h : Majorized P u A) (k : Majorized P v B) :
    Majorized P (fun z => u z + v z) (A+B) := h.combine k fun _ => norm_add_le _ _

theorem Majorized.sub (h : Majorized P u A) (k : Majorized P v B) :
    Majorized P (fun z => u z - v z) (A+B) := h.combine k fun _ => norm_sub_le _ _

theorem Majorized.twice (h : Majorized P u A) :
    Majorized P (fun z => 2*u z) (2*A) := by simpa only [two_mul] using h.add h

theorem Tested.pair {x y : Ω → H} (h : Tested P x A) (k : Tested P y B) :
    Majorized P (fun z => ⟪x z,y z⟫_ℂ) (A*B) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := k
  obtain ⟨hi,hc⟩ := ha.cross hb
  exact ⟨_,hi,hc,fun z => (norm_inner_le_norm _ _).trans
    (mul_le_mul (hu z) (hv z) (norm_nonneg _) (ha.nn z))⟩

structure TestedShifts (P : ProbabilityMeasure Ω) (M : Op) (f : H)
    (X : Ω → Op) (r A : ℝ) : Prop where
  zero : Tested P (fun z => X z f) A
  one : Tested P (fun z => bracket M (X z) f) (r*A)
  two : Tested P (fun z => double M (X z) f) (r^2*A)

theorem TestedShifts.cost (h : TestedShifts P N f X r A) (k : TestedShifts P M g Y r B)
    (he : ∀ a b : H, ⟪N a,b⟫_ℂ = ⟪a,M b⟫_ℂ) :
    Majorized P (fun z => secondPair N M (X z) (Y z) f g) (4*r^2*A*B) := by
  simp_rw [second_pair he]
  convert ((h.two.pair k.zero).sub (h.one.pair k.one).twice).add (h.zero.pair k.two) using 1
  ring

end Critical.Trajectory.FirstContact.Outer.Modulation
