import PaperAlignment.EarlierFocusedRange
import PaperAlignment.EarlierFocusedIdle

/-! A single exponentially small envelope controls the far tail of the physical jump in either direction. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedMistUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem jump_operator_estimate {hi : i ≤ endIndex} {e : s.Shot y} {X : TangentV}
    (hl : (ind i) ≤ s.grid.firstFace y)
    (hf : d.room.self_of_nhds.Follows z (passing w A (r₀) X)
      (d.state hi X z) (ind i) (s.grid.firstFace y))
    (h : ∀ j ≤ s.grid.firstFace y, scaling w A (r₀) X * ‖d.state hi X z j‖ ≤ Z) :
    d.jumpMist y hi X z ≤ (2*Real.exp (-(earlierDecay q/2*(A^2/10))))*Z := by
  have he : d.state hi X z (s.grid.firstFace y) - d.state hi X z (ind i) = d.changeSum y hi X z :=
    d.room.self_of_nhds.charges z (passing w A (r₀) X) _ hf hl le_rfl
  have hσ : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  rw [jumpMist,jumpOperator,←he,←Complex.coe_smul,norm_smul,Complex.norm_real,norm_neg,Real.norm_of_nonneg hσ.le]
  have h₁ := mul_le_mul_of_nonneg_left (norm_sub_le (d.state hi X z (s.grid.firstFace y))
    (d.state hi X z (ind i))) hσ.le
  rw [mul_add] at h₁
  exact (mul_le_mul_of_nonneg_right (h₁.trans (add_le_add (h _ le_rfl) (h _ hl)))
    (Real.exp_pos _).le).trans_eq (by ring)

theorem jump_mist_idle (d : Board s w N θ M) (hi : i ≤ endIndex)
    (X : TangentV) (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (hv : forward (r₀) w.2.1.2.1 X = 0) :
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) → d.jumpMist y hi X z ≤ 0 := by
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
  filter_upwards [(ae_restrict_iff' (d.room.self_of_nhds.safe_meas e.bound)).mp
    (d.point_follows e hi hr ho),ae_all_iff.mpr (fun j => ae_all_iff.mpr (hh j))]
    with z hp h hz
  simpa only [mul_zero] using jump_operator_estimate (e:=e) hl (hp hz) (fun j hj => h j hj hz)

theorem jump_mist_one (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (e : s.Shot y) (hr : Regime C N θ)
    (ho : Room.WindowResponse d.room.self_of_nhds (d.motion hi X).response (d.motion hi X).off)
    (hl : (ind i) ≤ s.grid.firstFace y)
    (h : d.ThermalReserve 256) {H₁ : ℝ} (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A)
    (hδ : 20*(historyExponent m+82)/earlierDecay q ≤ A) :
    ∃ U : (ℕ → Ω) → ℝ, Bound ν₀ 128 U (Real.exp (-2*A)*H₁) ∧
      ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) → d.jumpMist y hi X z ≤ U z := by
  have hH := (norm_nonneg _).trans hv
  by_cases hv' : forward (r₀) w.2.1.2.1 X = 0
  · exact ⟨_,(Bound.zero (H:=ℝ)).mono (by positivity),d.jump_mist_idle hi X e hr ho hl hv'⟩
  let ξ := historyExponent m + 82
  let t := 2*Real.exp (-(earlierDecay q/2*(A^2/10)))
  have ht' : 0 ≤ t := by unfold t; positivity
  have hξ : historyExponent m + 2 + 80 ≤ ξ := by unfold ξ;linarith only []
  have ht : t ≤ 3*Real.exp ((13-ξ)*A) := by
    have hδ₀ : 0 < earlierDecay q := (Room.compact_pulse q).choose_spec.choose_spec.2.1
    refine mul_le_mul (by norm_num : (2:ℝ) ≤ 3) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by norm_num)
    unfold ξ
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ₀).mp hδ) s.pos.le,s.pos]
  have hs := (balancing_norm (w:=w) s.pos.le hv').trans hv
  obtain ⟨U,hU,hu⟩ := d.earlier_focus_envelope hi X h hv hs
  have hn' : (s.grid.k:ℝ)+1 ≤ Real.exp A := by
    refine (add_le_add s.grid.count le_rfl).trans ?_
    have he := Real.add_one_le_exp (A/2)
    rw [show A = A/2+A/2 by ring,Real.exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by linarith only [hA]) he)
    linarith only [mul_le_mul_of_nonneg_right hn s.pos.le,s.pos]
  have hB := ((Bound.constant (μ:=ν₀) (p:=128) (x:=H₁) (Real.norm_of_nonneg hH).le).add
    hU (by decide)).scale t
  rw [Real.norm_of_nonneg ht'] at hB
  refine ⟨_,hB.mono (earlier_focus_tail_pay hA hn' (historyExponent_nonneg m) hH hξ ht' ht),?_⟩
  have hm := d.room.self_of_nhds.safe_meas e.bound
  filter_upwards [hu,(ae_restrict_iff' hm).mp (d.point_follows e hi hr ho)] with z hz hf
  obtain ⟨hU₀,hj⟩ := hz
  intro hz
  have hw (l) (hl : l ≤ s.grid.firstFace y) : z ∈ d.room.self_of_nhds.safe l := by
    intro hh
    rcases hh with hh | hh
    · exact hz (Or.inl hh)
    obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp hh
    exact hz (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hl),hv⟩))
  have hs₀ (l) (hl : l ≤ s.grid.firstFace y) :=
    (hj l (hl.trans e.bound) (hw l hl)).trans (le_add_of_nonneg_left hH)
  exact jump_operator_estimate (e:=e) hl (hf hz) hs₀

end Board
end Gauge
end Critical.Shield.Method.Vary