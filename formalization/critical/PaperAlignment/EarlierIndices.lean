import PaperAlignment.EarlierArc

/-! A bounded list of indices contains every nonzero intermediate
mask in the observation region, on either side of the comparison. -/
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


variable {Z y : ℝ} {z : ℕ → Ω}
local notation "n₀" => (⌊A⌋₊:ℝ)


local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => historyDepth θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k

def ActiveSet (i k n : ℕ) (x : UnitTorus) (z : ℕ → Ω) :=
  ∃ D : Finset ℕ, D.card ≤ n ∧
    ∀ j ∈ Finset.Ico (level s N θ i) (level s N θ k),
    ∀ u, dist u x ≤ A^2*Tangent.Radii.radius N A θ k →
      d.room.self_of_nhds.mask j z u ≠ 0 → j ∈ D

theorem point_indices (hr : Regime C N θ) (hk : k < endIndex)
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (ind (k+1)) n dep A)
    (a : idx) (x : UnitTorus) :
    d.ActiveSet ((which) a) (k+1) n x z := by
  have hA := s.pos
  let i := (which) a
  have hi : i ≤ k := candidate_le _
  have hs : rad (k+1) ≤ Real.sqrt (s.grid.t (ind (k+1)+1)) :=
    Real.le_sqrt_of_sq_le (d.level_square hk le_rfl (d.restart_level_open hk))
  have hu : s.grid.t (ind (k+1)+1) ≤ A^(dep) * rad i^2 := by
    have ha := d.fit.positive.le.trans d.fit.low
    have he := d.fit.site_ratio hr (hi.trans k.le_succ) hk
    have hw : 4*(k+1-i)+1 ≤ dep := by
      have hh := candidate_lower (θ:=θ) (p:=chosenPower Z) (k:=k) a
      unfold historyDepth i
      omega
    refine (d.level_bound hk).trans ((mul_le_mul_of_nonneg_left he s.pos.le).trans ?_)
    rw [←mul_assoc,mul_comm A,←pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hw) (sq_nonneg _)
  obtain ⟨D,hD,ht⟩ := hz (ind (k+1)) le_rfl (d.restart_level_open hk) x
  refine ⟨D,hD,?_⟩
  intro j hj u hd hm
  obtain ⟨hj',hj''⟩ := Finset.mem_Ico.mp hj
  have h : rad i^2 ≤ s.grid.t (j+1) :=
    d.level_square (hi.trans hk.le) hj' (hj''.trans (d.restart_level_open hk))
  exact ht j hj'' (hu.trans (mul_le_mul_of_nonneg_left h (by positivity))) u
    (hd.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      hs (d.fit.pos hk).le (by positivity))) hm

end Board
end Gauge
end Critical.Shield.Method.Vary