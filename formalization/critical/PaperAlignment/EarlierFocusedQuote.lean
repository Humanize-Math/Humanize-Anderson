import PaperAlignment.EarlierFocusedRange
import PaperAlignment.EarlierCollect

/-! Locality and separation of the actual scaled restart jump. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedQuoteUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {p : PT}

theorem jump_edge_size {hi : i ≤ endIndex} {e : s.Shot y} {X : TangentV}
    (hs : Alarm.Thermal.Slender y) (hY : 0 ≤ Y)
    (hu : EarlierOn p.2 (A^2*Real.exp y) (d.jumpOperator y hi X z) (Y/(d.point e).S))
    (ht : d.jumpMist y hi X z ≤ Y) :
    ‖d.jumpEdge e hi X z p‖ ≤ 3*(earlierC q)^2*Y := by
  obtain ⟨_,hd,_,hf⟩ := d.earlier_columns e hs z
  have ha := (d.point e).positive
  have ht' := jump_mist_scale (e:=e) hs hY (ht.trans_eq (mul_one Y).symm) zero_le_one
  rw [mul_one] at ht'
  have hh := earlier_jump_one (a:=d.point e) (p:=p) (Real.exp_pos _) (by positivity)
    (by rw [dist_self];positivity) hd.le (by positivity) hu hf ht'
  rw [mul_div_cancel₀ _ ha.ne'] at hh
  exact hh

theorem jump_edge_separated {hi : i ≤ endIndex} {e : s.Shot y} {X : TangentV}
    (hs : Alarm.Thermal.Slender y) (hY : 0 ≤ Y)
    (hR : Real.exp y ≤ R) (hS : R ≤ A^2*Real.exp y) (hd : R ≤ dist p.1 p.2)
    (hE : 0 ≤ E) (he : E ≤ 1) (hδ : Real.exp (-(earlierDecay q*(R/Real.exp y/10))) ≤ E)
    (hu : EarlierOn p.2 (A^2*Real.exp y) (d.jumpOperator y hi X z) (Y/(d.point e).S))
    (ht : d.jumpMist y hi X z ≤ Y*E) :
    ‖d.jumpEdge e hi X z p‖ ≤ 9*(earlierC q)^2*Y*E := by
  obtain ⟨_,hd',_,hf⟩ := d.earlier_columns e hs z
  have ha := (d.point e).positive
  have hh := earlier_jump_separation (a:=d.point e) (p:=p) (Real.exp_pos _) hR hS
    (by rw [dist_self];positivity) hd'.le (by positivity) hE he hδ hu hf
    (jump_mist_scale (e:=e) hs hY ht hE) hd (d.jumpOperator_short e hi X z)
  rw [mul_div_cancel₀ _ ha.ne'] at hh
  exact hh

theorem jump_edge_local {hi : i ≤ endIndex} {e : s.Shot y} {X : TangentV}
    (hY : 0 ≤ Y) (hR : 0 ≤ R) (hS : R ≤ A^2*Real.exp y)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hE : 0 ≤ E) (he : E ≤ 1)
    (hδ : Real.exp (-(earlierDecay q*(R/Real.exp y/10))) ≤ E)
    (hγ : Real.exp (-(γ/2*(U/Real.exp y))) ≤ E) (hd : dist p.1 p.2 ≤ U/240)
    (hn : d.NearInputs e V p.1 U (D*Real.exp (-(γ*(U/Real.exp y)))) z z')
    (hu : ∀ v, v = z ∨ v = z' →
      EarlierOn p.2 (A^2*Real.exp y) (d.jumpOperator y hi X v) (Y/(d.point e).S) ∧
      d.jumpMist y hi X v ≤ Y*E)
    (hm : EarlierOn p.2 R (d.jumpOperator y hi X z' - d.jumpOperator y hi X z)
      (K*(Y/(d.point e).S*E))) :
    ‖d.jumpEdge e hi X z p - d.jumpEdge e hi X z' p‖ ≤ focusJumpChange (earlierC q) D K*Y*E := by
  obtain ⟨hs,hU,_,_,hp,_⟩ := hn
  obtain ⟨_,hd',_,hf⟩ := d.earlier_columns e hs z
  have hg := (d.earlier_columns e hs z').2.2.2
  have ha := (d.point e).positive
  have h₁ := hu z (Or.inl rfl)
  have h₂ := hu z' (Or.inr rfl)
  have hh := earlier_jump_twin (a:=d.point e) (p:=p) (Real.exp_pos _) hR hS
    (by rw [dist_self];positivity) hd'.le (by positivity) hD hK hE he hγ hδ h₁.1 h₂.1
    hm hf hg (fun u hu => (hp u (by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · rw [dist_self]; positivity
      exact hd)).trans_eq (by ring))
    (jump_mist_scale (e:=e) hs hY h₁.2 hE) (jump_mist_scale (e:=e) hs hY h₂.2 hE)
  rw [mul_div_cancel₀ _ ha.ne'] at hh
  rw [norm_sub_rev]
  exact hh

end Board
end Gauge
end Critical.Shield.Method.Vary