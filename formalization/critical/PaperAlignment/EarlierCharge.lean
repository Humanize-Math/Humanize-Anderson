import PaperAlignment.EarlierFlow

/-! Exact decomposition of the intermediate response as the sum of inserted derivatives. -/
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

def inserted (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (j : ℕ) :=
  (h₀).maskRate j z (passing w A (r₀) X) (d.state hi X z j)

def changeSum (y : ℝ) (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  ∑ j ∈ Finset.Ico (ind i) (s.grid.firstFace y), s.update j (d.inserted hi X z j)

theorem earlier_point_charges (hi : i ≤ endIndex) (hr : Regime C N θ)
    (hl : ind i ≤ s.grid.firstFace y) {X : TangentV}
    (ho : Room.WindowResponse (h₀) (d.motion hi X).response (d.motion hi X).off) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (s.grid.firstFace y) → z ∈ (h₀).safe (ind i) →
    ∀ p : PT, d.pointChange e hi X z p = Reading.jump (d.point e) z
      (-(scaling w A (r₀) X) • d.changeSum y hi X z) p := by
  have hm := (h₀).safe_meas e.bound
  have hm' := (h₀).safe_meas (s.scheduled d.fit d.small hi).bound
  filter_upwards [(ae_restrict_iff' hm).mp (d.point_force_eq e hi X),
    (ae_restrict_iff' hm').mp (d.force_eq hi hi X),
    (ae_restrict_iff' hm).mp (d.point_follows e hi hr ho)] with z h₁ h₂ h₃ hz hz' p
  have ht := (h₀).charges z (passing w A (r₀) X) (d.state hi X z) (h₃ hz) hl le_rfl
  change _ = d.changeSum y hi X z at ht
  rw [pointChange,h₁ hz,h₂ hz',←smul_sub,ht]

theorem active_rates {z : ℕ → Ω} {x : UnitTorus} (hi : i ≤ endIndex) (X : TangentV)
    (hf : s.grid.firstFace y ≤ ind k) (hu : Real.exp y ≤ rad k)
    (hc : d.ActiveSet i k n x z) :
    ∃ D : Finset ℕ, D.card ≤ n ∧
      ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y), j ∉ D →
        ∀ u, dist u x ≤ A^2*Real.exp y → d.inserted hi X z j u = 0 := by
  obtain ⟨D,hD,hd⟩ := hc
  refine ⟨D,hD,?_⟩
  intro j hj hn u hu'
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
  apply (h₀).vanishing
  by_contra hm
  exact hn (hd j (Finset.mem_Ico.mpr ⟨h₁,h₂.trans_le hf⟩) u
    (hu'.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) hm)


end Board
end Gauge
end Critical.Shield.Method.Vary