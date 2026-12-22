import Critical.TransitSparseColumns
import Critical.TransitSparseProjection

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseKernelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent.Even
open scoped ENNReal
variable (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator)

/-- Pointwise in the two spatial arguments after heat smoothing. All
three estimates are required only on the active part of the cell. -/
def PulseTests (l : ℕ) (i : Fin (s.grid.tiles l).n) (F G : ℝ) :=
  ∃ (f : Pulse (Seed.product P) (h.safe (j₀)) 32 F)
    (g k : Pulse (Seed.product P) (h.safe (j₀)) 16 (G/2)),
    ∀ᵐ z ∂ν, z ∈ h.alarmCell l i →
      let X := sandwich (b₀) z v.2.1 (V (i₀) z)
      let e := physicalHeatVector (L := 1) (warm_pos (a₀).positive)
      let t := region s l i
      f.dominates t (a₀).base z (fun u => blur s l ((a₀).G z (e u))) ∧
      g.dominates t ((a₀).base/(b₀).base^2) z (fun u =>
        blur s l ((X * pull (a₀) (b₀) z) (e u))) ∧
      k.dominates t ((a₀).base/(b₀).base^2) z (fun u =>
        blur s l ((X.adjoint * smooth (a₀) (b₀) z) (e u)))

theorem columns_of_tests (l : ℕ) (i : Fin (s.grid.tiles l).n) {F G : ℝ}
    (ht : PulseTests p r h v V l i F G) :
    LocalColumns p r h v V l i F G := by
  obtain ⟨f,g,k,hf⟩ := ht
  let t := region s l i
  have he := measurable_region s l i
  refine ⟨f.response t,fun z => g.response t z+k.response t z,f.response_bound t,
    ((g.response_bound t).add (k.response_bound t) (by decide)).mono (by linarith),
    f.response_nn t,fun z => add_nonneg (g.response_nn t z) (k.response_nn t z),?_⟩
  filter_upwards [hf] with z hz
  intro hi
  obtain ⟨h₁,h₂,h₃⟩ := hz hi
  have hc := (b₀).base_pos
  have hd := div_nonneg (a₀).base_pos.le (sq_nonneg (b₀).base)
  refine ⟨f.controls he (a₀).base_pos.le h₁,?_⟩
  refine (mul_le_mul_of_nonneg_left (add_le_add (g.controls he hd h₂)
    (k.controls he hd h₃)) (sq_nonneg (b₀).base)).trans_eq ?_
  unfold mass
  field_simp
  ring

def KernelTests := ∀ l ∈ Finset.Ico (i₀) (j₀),
  ∃ F G H : ℝ, q.setup.M * (F*G + sensorFactor m*H*(F*F)) ≤ source β A v ∧
    Sensor (y := y) h v V l H ∧ ∀ i, PulseTests p r h v V l i F G

theorem of_kernel (hd : KernelTests p r h v V) : CellsBound p r h v V := by
  apply of_columns
  intro l hl
  obtain ⟨F,G,H,hc,hs,hf⟩ := hd l hl
  exact ⟨F,G,H,hc,hs,fun i => columns_of_tests p r h v V l i (hf i)⟩

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
