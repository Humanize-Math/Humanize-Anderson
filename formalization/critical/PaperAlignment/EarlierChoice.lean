import PaperAlignment.EarlierPair
import PaperAlignment.EarlierDepth

/-! Common choices for pairs, without differentiating indicators.
F=A recovers the original polynomial window. F=A² supplies a
ball larger than the n³s ball used in the paper. -/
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

def candidate (θ : ℝ) (p k : ℕ) (a : ℕ) :=
  k-(pdepth θ p+1)-a*pairStep θ

theorem candidate_le (a : ℕ) : candidate θ p k a ≤ k :=
  (Nat.sub_le _ _).trans (Nat.sub_le _ _)

theorem candidate_lower (a : Fin (2*n+1)) :
    k ≤ candidate θ p k a + lagRange θ p n := by
  have hh := Nat.mul_le_mul_right (pairStep θ) (show a.val ≤ 2*n from Nat.le_of_lt_succ a.isLt)
  unfold candidate lagRange
  omega

theorem candidate_upper (a : Fin (2*n+1)) (hn : lagRange θ p n ≤ k) :
    candidate θ p k a + (pdepth θ p+1) ≤ k := by
  unfold lagRange at hn
  unfold candidate
  omega

theorem candidate_sep (h : Fit N A θ) (hk : k < endIndex)
    (hN : 2 ≤ N) (hA : 10 ≤ A) (hn : lagRange θ p n ≤ k)
    (a b : Fin (2*n+1)) (hab : a < b) :
    A^2*(100*rad (candidate θ p k b)^2) ≤ rad (candidate θ p k a)^2 := by
  have hm := Nat.mul_le_mul_right (pairStep θ) (show a.val+1 ≤ b.val from hab)
  have hu := Nat.mul_le_mul_right (pairStep θ) (show b.val ≤ 2*n from Nat.le_of_lt_succ b.isLt)
  rw [Nat.succ_mul] at hm
  unfold lagRange at hn
  have he : candidate θ p k b + pairStep θ ≤ candidate θ p k a := by
    unfold candidate
    omega
  have hh := far_ratio (p := 2) h hN ((candidate_le a).trans hk.le) he
  have hp := h.pos ((candidate_le (p := p) (θ := θ) b).trans hk.le)
  have ha : 0 < A := by linarith
  rw [←mul_assoc]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh.le 2)
  rw [mul_pow,sq (A^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))
    (sq_nonneg _)

theorem paired_candidates (g : Regime C N θ) (hk : k < endIndex)
    (hA : 10 ≤ A) (hn : lagRange θ p n ≤ k) {F : ℝ} (hF : A ≤ F)
    (x : UnitTorus) {z z' : ℕ → Ω}
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (ind (k+1)) n (historyDepth θ p n) F)
    (hz' : Cloud.CompactPast s.grid (fun r => (h₀).mask r z')
      (ind (k+1)) n (historyDepth θ p n) F) :
    ∃ a : Fin (2*n+1), ∀ v, v = z ∨ v = z' →
      (h₀).Vacant v x (F^2*rad (k+1)) (100*rad (candidate θ p k a)^2)
        (ind (candidate θ p k a)) (ind (k+1)) := by
  have hN : 2 ≤ N := by linarith only [hA,d.fit.high]
  let pick := fun a : Fin (2*n+1) => candidate θ p k a
  have h₃ (a) : pick a ≤ endIndex := (candidate_le _).trans hk.le
  have hs : rad (k+1) ≤ Real.sqrt (s.grid.t (ind (k+1)+1)) :=
    Real.le_sqrt_of_sq_le (d.level_square hk le_rfl (d.restart_level_open hk))
  have hu (a : Fin (2*n+1)) : s.grid.t (ind (k+1)+1) ≤ F^(historyDepth θ p n) * rad (pick a)^2 := by
    have ha := d.fit.positive.le.trans d.fit.low
    have he := d.fit.site_ratio g ((candidate_le (θ:=θ) (p:=p) a.val).trans k.le_succ) hk
    have hw : 4*(k+1-pick a)+1 ≤ historyDepth θ p n := by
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
  exact (h₀).earlier_pair (d.restart_level_open hk) le_rfl hF hs x
    (fun a => ind (pick a)) (fun a => rad (pick a)^2)
    (fun a => sq_pos_of_pos (d.fit.pos (h₃ a))) (candidate_sep d.fit hk hN hA hn)
    hu hd hz hz'

end Board
end Gauge
end Critical.Shield.Method.Vary