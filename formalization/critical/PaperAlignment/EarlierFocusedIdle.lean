import PaperAlignment.EarlierFocusedUniform

/-! The zero forward velocity needs no division by its norm. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedIdleUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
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

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


open scoped ENNReal

theorem earlier_focus_idle_guard (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (hv : forward (r₀) w.2.1.2.1 X = 0) :
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
      d.current hi hi X z = 0 ∧ ∀ δ ξ : ℝ, ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
        d.focusTail hi X z δ ξ j ≤ 0 := by
  have hh (j : ℕ) (hj : j ≤ s.grid.firstFace y) :
      ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        scaling w A (r₀) X * ‖d.state hi X z j‖ ≤ 0 := by
    have hu := hj.trans e.bound
    obtain ⟨Y,hY,he⟩ := d.idle_charge hv hi j hu
    have he₀ := hY.upper
    rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he₀
    have hZ := (eLpNorm_eq_zero_iff hY.measured (by norm_num : (256:ℝ≥0∞) ≠ 0)).mp (by
      simpa only [Nat.cast_ofNat] using he₀)
    filter_upwards [he,hZ,(ae_restrict_iff' (d.room.self_of_nhds.safe_meas hu)).mp
      (d.state_scale (X:=X) hi hu)] with z h₁ h₂ h₃ hz
    have hs : z ∈ d.room.self_of_nhds.safe j := by
      intro h
      rcases h with h | h
      · exact hz (Or.inl h)
      obtain ⟨l,hl,hv⟩ := mem_iUnion₂.mp h
      exact hz (Or.inr (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le hj),hv⟩))
    rw [h₃ hs,hv,map_zero,zero_sub,norm_neg]
    exact h₁.trans_eq h₂
  filter_upwards [d.prior_idle hi hi hv,(ae_restrict_iff' (d.room.self_of_nhds.safe_meas e.bound)).mp
    (d.point_follows e hi hr ho),ae_all_iff.mpr (fun j => ae_all_iff.mpr (hh j))]
    with z hz hp h hz'
  refine ⟨hz,?_⟩
  intro δ ξ j hj
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
  have h₀' : ‖forward (r₀) w.2.1.2.1 X‖ ≤ 0 := by rw [hv,norm_zero]
  simpa only [zero_div,mul_zero] using
    (earlier_focus_prefix_budget (δ:=δ) (ξ:=ξ) (hu.trans_le e.bound) hl hu.le
      (hp hz') h₀' (fun l hl => h l hl hz'))

theorem earlier_focus_idle {hk : k < endIndex} (e : s.Shot y) {X : TangentV}
    {ν : ℝ} (hr : Regime C N θ)
    (ho : ∀ i, ∀ hi : i ≤ endIndex, Room.WindowResponse d.room.self_of_nhds
      (d.motion hi X).response (d.motion hi X).off)
    (hv : forward (r₀) w.2.1.2.1 X = 0) (hZ : 0 ≤ Z) :
    d.FocusUniform y hk X ν n x b U δ₀ δ ξ E a g Z := by
  let I := Fin (2*(2*n)+1)
  have hi (j : I) : candidate θ (chosenPower ν) k j ≤ endIndex :=
    (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk.le
  have hh := ae_all_iff.mpr (fun j : I => d.earlier_focus_idle_guard (hi j) X e hr (ho _ (hi j)) hv)
  have hm := (rawInfo W (testing U b)).le
  have hS := d.room.self_of_nhds.safe_meas e.bound
  refine ⟨_,(Bound.zero (H:=ℝ)).mono hZ,?_⟩
  filter_upwards [ae_restrict_mem (hS.prod hS),
      ae_restrict_of_ae ((Twin.first ν₀ hm).quasiMeasurePreserving.ae hh),
      ae_restrict_of_ae ((Twin.second ν₀ hm).quasiMeasurePreserving.ae hh)]
      with z hz h₁ h₂ j i hj
  obtain ⟨hz₁,ht₁⟩ := h₁ j hz.1
  obtain ⟨hz₂,ht₂⟩ := h₂ j hz.2
  change d.current hj hj X z.1 = 0 at hz₁
  change d.current hj hj X z.2 = 0 at hz₂
  refine ⟨by simp,?_,?_⟩
  · intro v hw
    have hv : d.current hj hj X v = 0 ∧ ∀ ε κ : ℝ, ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
        d.focusTail hj X v ε κ j ≤ 0 := by
      rcases hw with rfl | rfl
      · exact ⟨hz₁,ht₁⟩
      exact ⟨hz₂,ht₂⟩
    refine ⟨?_,fun l hl => ?_⟩
    · simp [focusAbsolute,hv.1,focusRms,focusUnit,tapered,Reading.report,physicalHeatSmoothedKernel]
    simpa using And.intro (hv.2 δ₀ ξ l hl) (hv.2 (δ/2) ξ l hl)
  simp [focusRelative,hz₁,hz₂,focusRms,focusUnit,tapered,Reading.report,physicalHeatSmoothedKernel]

#print axioms earlier_focus_idle

end Board
end Gauge
end Critical.Shield.Method.Vary