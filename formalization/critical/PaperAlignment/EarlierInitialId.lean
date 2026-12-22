import PaperAlignment.EarlierRestart
import PaperAlignment.EarlierCells

/-! For the initial range the tangent starts from the actual bare jet. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



def firstInsert (v : Input) (z : ℕ → Ω) (j : ℕ) :=
  (h₀).maskRate j z v ((h₀).jet v s.surface j z)

def firstVariation (y : ℝ) (v : Input) (z : ℕ → Ω) :=
  (h₀).initialJet v s.surface z +
    ∑ j ∈ Finset.Ico 0 (s.grid.firstFace y), s.update j (d.firstInsert v z j)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem first_jet (v : Input) (z : ℕ → Ω) :
    (h₀).jet v s.surface (s.grid.firstFace y) z = d.firstVariation y v z := by
  let V (j : ℕ) := (h₀).jet v s.surface j z
  have hh : (h₀).Follows z v V 0 (s.grid.firstFace y) := fun _ _ => rfl
  have hs := (h₀).charges z v V hh (Nat.zero_le (s.grid.firstFace y)) le_rfl
  exact sub_eq_iff_eq_add'.mp hs

theorem first_report (X : TangentV) :
    let V := forward (r₀) w.2.1.2.1 X
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (s.grid.firstFace y) →
    ∀ (l : ℕ) (hl : l ≤ endIndex) (p : PT),
      Reading.report (d.point e).positive (d.pointRow e hl X z) p =
        Reading.report (d.point e).positive
          (Shot.sandwich (d.point e) z V.2.1 (d.firstVariation y V z)) p +
        ∑ j ∈ Finset.Ico 0 l, Reading.report (d.point e).positive (d.pointMotion e j X z) p := by
  intro V
  filter_upwards [d.point_entries e X,(ae_restrict_iff' ((h₀).safe_meas e.bound)).mp
    ((h₀).tangentJet_eq d.room e.bound V)] with z hz hv hs l hl p
  rw [hz 0 l (Nat.zero_le _) hl p,d.point_eq,pointForce,d.U_first,Pi.zero_apply,
    sub_zero,hv hs,d.first_jet]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem first_cells {z : ℕ → Ω} (ha : A ≥ 1)
    (hc : Cloud.RecentCells s.grid (fun r => (h₀).mask r z) s.grid.k n p)
    (hj : s.grid.firstFace y < s.grid.k)
    (ht : s.grid.t (s.grid.firstFace y+1) ≤ A^p*s.grid.t 0)
    (hu : Real.exp y ≤ Real.sqrt (s.grid.t (s.grid.firstFace y+1)))
    (x : UnitTorus) :
    ∃ D : Finset ((l : ℕ) × Fin (s.grid.tiles l).n), D.card ≤ n ∧
    ∀ j < s.grid.firstFace y, ∀ u, dist u x ≤ A^3*Real.exp y →
      (⟨j,(s.grid.tiles j).label u⟩ : (l : ℕ) × Fin (s.grid.tiles l).n) ∉ D →
        (h₀).mask j z u = 0 ∧ ∀ v, d.firstInsert v z j u = 0 := by
  obtain ⟨D,hD,hh⟩ := hc _ hj.le hj x
  refine ⟨D,hD,?_⟩
  intro j hj' u hd hn
  have hA := s.pos
  have hv := s.grid.increasing (Nat.zero_le (j+1)) (hj'.trans hj)
  have hm : (h₀).mask j z u = 0 := by
    by_contra he
    have hh' : A^3 ≤ A^4+1 :=
      (pow_le_pow_right₀ ha (by decide)).trans (le_add_of_nonneg_right zero_le_one)
    exact hn (hh j hj' (ht.trans (mul_le_mul_of_nonneg_left hv (by positivity))) u
      (hd.trans (mul_le_mul hh' hu (Real.exp_pos _).le (by positivity))) he)
  exact ⟨hm,fun _ => (h₀).vanishing _ _ _ _ _ hm⟩

end Board
end Gauge
end Critical.Shield.Method.Vary