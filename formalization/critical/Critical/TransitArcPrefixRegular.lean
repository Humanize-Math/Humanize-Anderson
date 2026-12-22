import Critical.TransitArcPrefixReading
import Critical.FastGridRegular


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixPathRegularInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

local notation "Input" => ℝ × State × State

theorem section_input (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (hb : β ≤ 1)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c) (hi : i < k) :
    ∃ H : ℝ≥0, LipschitzOnWith H (fun t => ((-scale j,
      curve j p z (segmentAt k i t,c (segmentAt k i t)),0) : Input)) (Icc 0 1) := by
  obtain ⟨L,hL⟩ := hc
  obtain ⟨A,hA,h⟩ := e.joint_lip w hb
  let H := max (L:ℝ) (max A ‖z.coordinates-p.coordinates‖)
  have h₁ : (L:ℝ) ≤ H := le_max_left _ _
  have h₂ : A ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : ‖z.coordinates-p.coordinates‖ ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hH := hA.trans h₂
  refine ⟨⟨H,hH⟩,LipschitzOnWith.of_dist_le_mul fun r hr u hu => ?_⟩
  let a := segmentAt k i r
  let b := segmentAt k i u
  have hm : |a-b| ≤ dist r u := by
    rw [Real.dist_eq]
    exact segment_lip (Nat.zero_lt_of_lt hi) _ _ _
  have hg := (h a (segment_mem hi hr) b (segment_mem hi hu) 0).1
  have hG : dist (matrix p z a) (matrix p z b) ≤ H*dist r u := by
    rw [dist_eq_norm,matrix,matrix,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
      Real.norm_eq_abs,mul_comm]
    exact mul_le_mul h₃ hm (abs_nonneg _) hH
  have hm' : dist a b ≤ dist r u := by rwa [Real.dist_eq]
  have h₀ : 0 ≤ H*dist r u := mul_nonneg hH dist_nonneg
  simp only [Prod.dist_eq,dist_self,max_le_iff]
  exact ⟨h₀,⟨⟨(hL.dist_le_mul a b).trans (mul_le_mul h₁ hm' dist_nonneg hH),
    by rw [Real.dist_eq]; exact hg.trans (mul_le_mul h₂ hm (abs_nonneg _) hH),hG⟩,h₀⟩⟩

theorem prefix_regular {y : ℝ} (q₀ : v.Shot y)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T)) (hi : i < k)
    (N : ℝ) :
    ∃ H : ℝ≥0, LipschitzOnWith H (fun t =>
      sectionAt j p z (v.prefixReading y N) c k i t 0) (Icc 0 1) := by
  have hb : β ≤ 1 := by linarith only [q.short]
  let f (u : ℝ) := curve j p z (segmentAt k i u,c (segmentAt k i u))
  have room (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : v.Room (-scale j,f u,0) := by
    have hu' := segment_mem hi hu
    have hv := e.safe w hb hT (lt_add_one T) (_,_) ⟨hu',Ioo_subset_Icc_self (hd _ hu')⟩
    exact v.room_end hv.toInside (hv.small.trans hs)
  obtain ⟨H,hH⟩ := section_input e w hb hc hi
  obtain ⟨A,hA⟩ := q₀.rawStrip_lip N
  refine ⟨A*H,LipschitzOnWith.of_dist_le_mul fun r hr u hu => ?_⟩
  unfold sectionAt
  rw [← q₀.prefix_eq (room _ hr),← q₀.prefix_eq (room _ hu),NNReal.coe_mul,mul_assoc]
  exact (hA.dist_le_mul _ (room _ hr) _ (room _ hu)).trans
    (mul_le_mul_of_nonneg_left (hH.dist_le_mul _ hr _ hu) A.coe_nonneg)

end Gauge
end Critical.Shield.Method.Vary
