import PaperAlignment.EarlierChoice

/-! The two physical samples use a common finite list at each
observation radius. The exponent in the paper is a real number. -/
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

variable {Z F : ℝ} {z z' : ℕ → Ω}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "m₀" => largePower θ (chosenPower Z) n
local notation "d₀" => historyDepth θ (chosenPower Z) n

theorem candidate_range (h : Fit N A θ) (g : Regime C N θ)
    (hk : k < endIndex) (hA : 10 ≤ A) (hl : rad k ≤ R) (hu : R ≤ rad (k+1))
    (hs : (n₀)^(m₀+2)*r₀ ≤ R) (a : Fin (2*n+1)) :
    let i := candidate θ (chosenPower Z) k a
    R/(n₀)^m₀ ≤ rad i ∧ rad i ≤ R/(n₀)^Z ∧
    k ≤ i+lagRange θ (chosenPower Z) n ∧ i+(pdepth θ 32+1) ≤ k := by
  intro i
  have hn := enough_lag h g hA hk hs hu
  have ha := candidate_upper a hn
  have hb : k ≤ i+lagRange θ (chosenPower Z) n := candidate_lower a
  have hi : i ≤ k := candidate_le _
  have hw := wide_ratio (n := n) (p := chosenPower Z) h g hA hk
    (hi.trans k.le_succ) (by omega)
  have he := far_ratio h (by linarith only [h.high,hA]) hk.le ha
  have hn' := (scale_floor hA).1
  have hn'' := zero_lt_one.trans hn'
  have hv : (n₀)^Z ≤ A^(chosenPower Z) := by
    refine le_trans ?_ (pow_le_pow_left₀ hn''.le (Nat.floor_le (by linarith)) (chosenPower Z))
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn'.le ((Nat.le_ceil Z).trans
      (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨(div_le_iff₀' (by positivity)).mpr (hu.trans hw),
    (le_div_iff₀' (by positivity)).mpr ((mul_le_mul_of_nonneg_right hv
      (h.pos (hi.trans hk.le)).le).trans (he.le.trans hl)),hb,?_⟩
  have hh : pdepth θ 32 ≤ pdepth θ (chosenPower Z) := by
    unfold pdepth
    apply Nat.ceil_mono
    have := h.power
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (show 32 ≤ chosenPower Z from le_max_left _ _)
    gcongr
  exact (Nat.add_le_add_left (Nat.succ_le_succ hh) _).trans ha

theorem common_boundary (g : Regime C N θ) (hk : k < endIndex)
    (hA : 10 ≤ A) (hF : A ≤ F) (hl : rad k ≤ R) (hu : R ≤ rad (k+1))
    (hs : (n₀)^(m₀+2)*r₀ ≤ R) (x : UnitTorus)
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (ind (k+1)) n d₀ F)
    (hz' : Cloud.CompactPast s.grid (fun r => (h₀).mask r z')
      (ind (k+1)) n d₀ F) :
    ∃ a : Fin (2*n+1), let i := candidate θ (chosenPower Z) k a
      R/(n₀)^m₀ ≤ rad i ∧ rad i ≤ R/(n₀)^Z ∧
      k ≤ i+lagRange θ (chosenPower Z) n ∧ i+(pdepth θ 32+1) ≤ k ∧
      ∀ v, v = z ∨ v = z' → (h₀).Vacant v x (F^2*rad (k+1))
        (100*rad i^2) (ind i) (ind (k+1)) := by
  obtain ⟨a,ha⟩ := d.paired_candidates g hk hA (enough_lag d.fit g hA hk hs hu) hF x hz hz'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := candidate_range d.fit g hk hA hl hu hs a
  exact ⟨a,h₁,h₂,h₃,h₄,ha⟩

theorem deep_of_common (g : Regime C N θ) (hk : k < endIndex)
    (hwide : 1024 ≤ N^θ) (hi : i ≤ k) (hF : A ≤ F) {x : UnitTorus}
    (h : (h₀).Vacant z x (F^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) :
    d.DeepVacant hk.le hi z x := by
  have hh : 512*rad k ≤ rad (k+1) := (le_div_iff₀ (d.fit.pos hk.le)).mp
    ((show (512:ℝ) ≤ N^θ/2 by linarith only [hwide]).trans (d.fit.ratio hk).1)
  have ht : 512*(A^2*rad k) ≤ F^2*rad (k+1) := by
    rw [mul_left_comm]
    exact mul_le_mul (pow_le_pow_left₀ s.pos.le hF _) hh
      (mul_nonneg (by norm_num) (d.fit.pos hk.le).le) (sq_nonneg _)
  unfold DeepVacant
  rw [d.site_time]
  intro y hy hy' v hv
  refine h y (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hy).1,
    (Finset.mem_Ico.mp hy).2.trans_le (d.level_le hk k.le_succ g)⟩) ?_ v
    (hv.trans (add_le_add ht le_rfl))
  linarith only [hy',sq_nonneg (rad i)]

#print axioms common_boundary

end Board
end Gauge
end Critical.Shield.Method.Vary