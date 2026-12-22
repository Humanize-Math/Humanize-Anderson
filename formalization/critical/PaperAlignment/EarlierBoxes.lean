import PaperAlignment.EarlierRange
import PaperAlignment.EarlierEnds

/-! Common boundaries at an arbitrary observation, allowing the two
ends of the tested response to range over the whole observation box. -/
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

theorem paired_boxes (g : Regime C N θ) (hk : k < endIndex)
    (hA : 10 ≤ A) (hn : lagRange θ p (2*n) ≤ k) {F : ℝ} (hF : A ≤ F)
    (pt : UnitTorus × UnitTorus) {z z' : ℕ → Ω}
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (ind (k+1)) n (historyDepth θ p (2*n)) F)
    (hz' : Cloud.CompactPast s.grid (fun r => (h₀).mask r z')
      (ind (k+1)) n (historyDepth θ p (2*n)) F) :
    ∃ a : Fin (2*(2*n)+1), ∀ v, v = z ∨ v = z' →
      ∀ x ∈ ({pt.1,pt.2} : Set UnitTorus), (h₀).Vacant v x (F^2*rad (k+1)) (100*rad (candidate θ p k a)^2)
        (ind (candidate θ p k a)) (ind (k+1)) := by
  have hN : 2 ≤ N := by linarith only [hA,d.fit.high]
  let pick := fun a : Fin (2*(2*n)+1) => candidate θ p k a
  have h₃ (a) : pick a ≤ endIndex := (candidate_le _).trans hk.le
  have hs : rad (k+1) ≤ Real.sqrt (s.grid.t (ind (k+1)+1)) :=
    Real.le_sqrt_of_sq_le (d.level_square hk le_rfl (d.restart_level_open hk))
  have hu (a : Fin (2*(2*n)+1)) : s.grid.t (ind (k+1)+1) ≤ F^(historyDepth θ p (2*n)) * rad (pick a)^2 := by
    have ha := d.fit.positive.le.trans d.fit.low
    have he := d.fit.site_ratio g ((candidate_le (θ:=θ) (p:=p) a.val).trans k.le_succ) hk
    have hw : 4*(k+1-pick a)+1 ≤ historyDepth θ p (2*n) := by
      have hh := candidate_lower (θ:=θ) (p:=p) (k:=k) a
      unfold historyDepth pick
      omega
    refine (d.level_bound hk).trans ((mul_le_mul_of_nonneg_left he s.pos.le).trans ?_)
    rw [←mul_assoc,mul_comm A,←pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ ha hw).trans
      (pow_le_pow_left₀ s.pos.le hF _)) (sq_nonneg _)
  have hd (a l) (ha : ind (pick a) ≤ l) (hl : l < ind (k+1)) :
      rad (pick a)^2 ≤ s.grid.t (l+1) :=
    d.level_square (h₃ a) ha (hl.trans (d.restart_level_open hk))
  exact (h₀).earlier_ends (d.restart_level_open hk) le_rfl hF hs pt
    (fun a => ind (pick a)) (fun a => rad (pick a)^2)
    (fun a => sq_pos_of_pos (d.fit.pos (h₃ a))) (candidate_sep d.fit hk hN hA hn)
    hu hd hz hz'


variable {Z F : ℝ} {z z' : ℕ → Ω}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "m₀" => largePower θ (chosenPower Z) (2*n)
local notation "d₀" => historyDepth θ (chosenPower Z) (2*n)

theorem common_boxes (g : Regime C N θ) (hk : k < endIndex)
    (hA : 10 ≤ A) (hF : A ≤ F) (hl : rad k ≤ R) (hu : R ≤ rad (k+1))
    (hs : (n₀)^(m₀+2)*r₀ ≤ R) (pt : UnitTorus × UnitTorus)
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (ind (k+1)) n d₀ F)
    (hz' : Cloud.CompactPast s.grid (fun r => (h₀).mask r z')
      (ind (k+1)) n d₀ F) :
    ∃ a : Fin (2*(2*n)+1), let i := candidate θ (chosenPower Z) k a
      R/(n₀)^m₀ ≤ rad i ∧ rad i ≤ R/(n₀)^Z ∧
      k ≤ i+lagRange θ (chosenPower Z) (2*n) ∧ i+(pdepth θ 32+1) ≤ k ∧
      ∀ v, v = z ∨ v = z' → ∀ x ∈ ({pt.1,pt.2} : Set UnitTorus),
        (h₀).Vacant v x (F^2*rad (k+1))
        (100*rad i^2) (ind i) (ind (k+1)) := by
  obtain ⟨a,ha⟩ := d.paired_boxes g hk hA (enough_lag d.fit g hA hk hs hu) hF pt hz hz'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := candidate_range d.fit g hk hA hl hu hs a
  exact ⟨a,h₁,h₂,h₃,h₄,ha⟩


end Board
end Gauge
end Critical.Shield.Method.Vary