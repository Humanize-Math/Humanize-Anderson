import Critical.TransitFilteredJoin
import Critical.TransitFilteredGain
import Critical.TransitFilteredWide

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- On broad cells only the short initial run of insertions on the right
of the marked operator remains to be tested. -/
def FragmentTest (l : ℕ) (i : Fin (s.grid.tiles l).n) :=
  ∃ g : Pulse (Seed.product P) (h.safe (j₀)) 16 (markedAllowance β A v/2/4),
    ∀ᵐ z ∂ν, z ∈ h.alarmCell l i →
      let X := sandwich (b₀) z v.2.1 (V (i₀) z)
      let e := physicalHeatVector (L := 1) (warm_pos (a₀).positive)
      g.dominates (region s l i) ((a₀).base/(b₀).base^2) z (fun u =>
        blur s l (X (fragment p r h z (e u))))

def ShortChecks := ∀ l ∈ Finset.Ico (i₀) (j₀),
  Sensor (y := y) h v V l (markedAllowance β A v) ∧
  (∀ i, ¬Broad s x l → Marked p r h v V l i) ∧
  (∀ i, Broad s x l → FragmentTest p r h v V l i)

theorem filtered_marked {C c D : ℝ} (ha : Threshold q 0 (5*A/4)) (ha' : 40000 ≤ A)
    (hx : -A/88 ≤ x) (hx' : x ≤ -A/90) (hy : -A/100 ≤ y) (hy' : y ≤ 0)
    (hc : Clearance A C c) (hd : D ≤ C*Real.exp (-6*A/25))
    (hf : FilteredCost ((ν₀).restrict (h.safe i₀)) (warm_pos (b₀).positive)
      (fun z => sandwich (b₀) z v.2.1 (V (i₀) z)) (Real.exp (c*A)) (D/(b₀).S^3))
    (ht : ShortChecks p r h v V) :
    MarkedChecks p r h v V := by
  have he : x ≤ y := by linarith only [s.pos,hx',hy]
  have hi : i₀ ≤ j₀ := p.face_le he
  obtain ⟨g,hg⟩ := gain r h v V hx hi hc hd hf
  have hb := later_base p r h he
  intro l hl
  obtain ⟨hs,hn,hu⟩ := ht l hl
  refine ⟨hs,fun i => ?_⟩
  by_cases hw : Broad s x l
  · obtain ⟨k,hk⟩ := hu i hw
    refine ⟨g.join k,g.expand,?_⟩
    filter_upwards [hg,hk] with z hz hz'
    intro hu'
    let e := physicalHeatVector (L := 1) (warm_pos (a₀).positive)
    let T := sandwich (b₀) z v.2.1 (V (i₀) z)
    have h₁ : g.dominates (region s l i) ((a₀).base/(b₀).base^2) z (fun u =>
        blur s l (T (suffix p r h z (e u)))) :=
      hz hb (fun u => wide_blur p r h ha ha' hx hy' (Finset.mem_Ico.mp hl).2 hw
        (Or.inl rfl) (prepared p r h ha ha' hx hx' hy hy' z u).1)
    have h₂ : g.dominates (region s l i) ((a₀).base/(b₀).base^2) z (fun u =>
        blur s l ((T.adjoint * smooth (a₀) (b₀) z) (e u))) :=
      hz hb (fun u => wide_blur p r h ha ha' hx hy' (Finset.mem_Ico.mp hl).2 hw
        (Or.inr rfl) (prepared p r h ha ha' hx hx' hy hy' z u).2)
    refine ⟨?_,h₂⟩
    have hc' := g.join_dominates k (zero_le_one.trans hb) h₁ (hz' hu')
    simp only [ContinuousLinearMap.mul_apply,split_pull p r h,map_sub]
    exact hc'
  exact hn i hw

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
