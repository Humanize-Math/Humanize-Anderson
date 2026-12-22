import Critical.AnnulusBallPause

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallZeroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem inert_cap {Z : Type} [NormedAddCommGroup Z] {f : (ℕ → Ω) → Z}
    (hu : Even.Capped ν₀ 128 f 0) {p : ℕ} : Even.Capped ν₀ p f 0 := by
  obtain ⟨Y,hY,hy⟩ := hu
  have hh : Y =ᵐ[ν₀] 0 := (eLpNorm_eq_zero_iff (p:=((128:ℕ):ℝ≥0∞)) hY.measured (by simp)).mp
    (le_zero_iff.mp (by simpa using hY.upper))
  exact ⟨_,Even.Bound.zero,(hy.and hh).mono fun _ hz => hz.1.trans_eq hz.2⟩

theorem inert (hv : forward (r₀) w.2.1.2.1 X = 0) {p : ℕ} {c : ℝ} (hh : 0 ≤ H) :
    d.Higher X p H c := by
  let V (l : ℕ) := (Room.motionBudget s:ℝ)*‖(h₀).combined (coord (endLevel+1)) l‖
  let R := ∑ l ∈ Finset.range (s.grid.k+1), V l
  have hv' (l) : 0 ≤ V l := mul_nonneg (NNReal.coe_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => hv' _
  have hb (l) (hl : l ≤ s.grid.k) : V l ≤ R :=
    Finset.single_le_sum (f:=V) (fun _ _ => hv' _) (Finset.mem_range.mpr (Nat.lt_succ.mpr hl))
  have hz : d.JetCap X 0 := by
    intro l _
    rw [hv,zero_mul]
    simpa only [map_zero] using
      (Even.Bound.zero (μ:=ν₀) (p:=128) (H:=Op)).capped
  have he : 0 ≤ Real.exp (c*A)*H := by positivity
  refine ⟨by rw [hv,norm_zero];exact he,?_,?_⟩
  · intro l hl
    have hu := hz l hl
    rw [zero_mul] at hu
    exact (inert_cap hu).mono he
  intro i hi l hl
  have hu := d.walk_128 X hz le_rfl hr hb hi l hl
  simp only [initialBill,hv,norm_zero,mul_zero,zero_mul,sub_zero] at hu
  exact (inert_cap hu).mono he

end Board
end Gauge
end Critical.Shield.Method.Vary

