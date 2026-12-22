import Critical.TransitSparseForward

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseMarkedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Room Spatial
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

/-- Two heat responses carrying the earlier tangent. No unmarked column
or alarm probability is part of this test. -/
def Marked (l : ℕ) (i : Fin (s.grid.tiles l).n) :=
  ∃ g k : Pulse (Seed.product P) (h.safe (j₀)) 16 (markedAllowance β A v/2),
    ∀ᵐ z ∂ν, z ∈ h.alarmCell l i →
      let X := sandwich (b₀) z v.2.1 (V (i₀) z)
      let e := physicalHeatVector (L := 1) (warm_pos (a₀).positive)
      let t := region s l i
      g.dominates t ((a₀).base/(b₀).base^2) z (fun u =>
        blur s l ((X * pull (a₀) (b₀) z) (e u))) ∧
      k.dominates t ((a₀).base/(b₀).base^2) z (fun u =>
        blur s l ((X.adjoint * smooth (a₀) (b₀) z) (e u)))

def MarkedChecks := ∀ l ∈ Finset.Ico (i₀) (j₀),
  Sensor (y := y) h v V l (markedAllowance β A v) ∧ ∀ i, Marked p r h v V l i

include r in
theorem pulse_lower (hx : -A/88 ≤ x) {l : ℕ} (hl : i₀ ≤ l)
    (hj : l < s.grid.k) : Real.exp (-A/30) ≤ s.grid.t (l+1) := by
  have hh : x ≤ s.grid.logPoint (l+1) :=
    r.arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hl))
  have hi := s.grid.logPoint_time (l+1)
  rw [min_eq_left hj,RealAxis.HeatSymbol.time,neg_neg,← Real.exp_nat_mul] at hi
  rw [← hi,Real.exp_le_exp]
  norm_num
  linarith only [s.pos,hx,hh]

variable [StandardBorelSpace Ω]

theorem cells_marked {c : ℝ} (hy : y ≤ 0) (hx : -A/88 ≤ x)
    (hc : CanPay β c A)
    (ha : q.setup.M * (allowance β A * markedAllowance β A v +
      sensorFactor m * markedAllowance β A v * (allowance β A * allowance β A)) ≤
      source β A v)
    (he : PulseEnvelope (s.fixedCourse h.pos w.2.1) P (j₀) y A c (ℕ → Ω))
    (hm : MarkedChecks p r h v V) :
    CellsBound p r h v V := by
  have hd := recovered p h hy he
  apply of_kernel
  intro l hl
  obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ico.mp hl
  obtain ⟨h₁,h₂⟩ := hm l hl
  refine ⟨_,_,_,ha,h₁,?_⟩
  intro i
  obtain ⟨f,hf⟩ := forward_full p h hy hd hc l hl₂
    (pulse_lower r hx hl₁ (hl₂.trans_le p.bound)) i
  obtain ⟨g,k,hg⟩ := h₂ i
  exact ⟨f,g,k,hg.mono fun z hz hu => ⟨hf z,hz hu⟩⟩

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
