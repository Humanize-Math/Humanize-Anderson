import Critical.TransitFilteredJoin
import Critical.TransitFilteredGain
import Critical.TransitFilteredWide
import Critical.TransitFilteredAssemble

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredCellsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

/-- Two heat responses carrying the tangent, with separate left and
right endpoints of the resolvent difference. -/
def Paired (l : ℕ) (i : Fin (s.grid.tiles l).n) :=
  ∃ g k : Pulse (Seed.product P) (h.safe (j₀)) 16 (markedAllowance β A v/2),
    ∀ᵐ z ∂ν, z ∈ h.alarmCell l i →
      let X := sandwich (b₀) z v.2.1 (V (i₀) z)
      let e := physicalHeatVector (L := 1) (warm_pos (a₀).positive)
      let t := region s l i
      g.dominates t ((a₀).base/(b₀).base^2) z (fun u =>
        blur s l ((X * rightLeg p r h z l) (e u))) ∧
      k.dominates t ((a₀).base/(b₀).base^2) z (fun u =>
        blur s l ((X.adjoint * leftLeg p r h z l) (e u)))

def BoundaryMarks := ∀ l ∈ Finset.Ico (i₀) (j₀),
  Sensor (y := y) h v V l (markedAllowance β A v) ∧
  (s.grid.t (l+1) < (Real.exp (2*x)/8)*(⌊A⌋₊:ℝ)^2 → ∀ i, Paired p r h v V l i)

theorem all_paired {C c D : ℝ} (ha : Threshold q 0 (5*A/4)) (ha' : 40000 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0)
    (hc : Clearance A C c) (hd : D ≤ C*Real.exp (-6*A/25))
    (hf : FilteredCost ((ν₀).restrict (h.safe i₀)) (warm_pos (b₀).positive)
      (fun z => sandwich (b₀) z v.2.1 (V (i₀) z)) (Real.exp (c*A)) (D/(b₀).S^3))
    (ht : BoundaryMarks p r h v V) :
    ∀ l ∈ Finset.Ico (i₀) (j₀), ∀ i, Paired p r h v V l i := by
  have he : x ≤ y := by linarith only [s.pos,hx',hy]
  have hi : i₀ ≤ j₀ := p.face_le he
  obtain ⟨g,hg⟩ := gain r h v V hx hi hc hd hf
  have hb := later_base p r h he
  intro l hl i
  by_cases hw : Broad s x l
  · have hJ := (broad_iff p (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2).mp hw
    refine ⟨g.expand,g.expand,?_⟩
    filter_upwards [hg] with z hz
    intro _
    simp only [rightLeg,leftLeg,if_neg (not_lt.mpr hJ)]
    refine ⟨hz hb ?_,hz hb ?_⟩
    · intro u
      rw [ContinuousLinearMap.mul_apply,bridge_apply]
      exact wide_blur p r h ha ha' hx hy' (Finset.mem_Ico.mp hl).2 hw
        (T:=sandwich (b₀) z v.2.1 (V (i₀) z)) (U:=sandwich (b₀) z v.2.1 (V (i₀) z))
        (Or.inl rfl) (prepared p r h ha ha' hx hx' hy hy' z u).1
    · intro u
      rw [ContinuousLinearMap.mul_apply]
      exact wide_blur p r h ha ha' hx hy' (Finset.mem_Ico.mp hl).2 hw
        (T:=sandwich (b₀) z v.2.1 (V (i₀) z)) (U:=(sandwich (b₀) z v.2.1 (V (i₀) z)).adjoint)
        (Or.inr rfl) (prepared p r h ha ha' hx hx' hy hy' z u).2
  exact (ht l hl).2 ((div_lt_iff₀ (sq_pos_of_pos s.rolling_good.2.1.1)).mp (lt_of_not_ge hw)) i

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
