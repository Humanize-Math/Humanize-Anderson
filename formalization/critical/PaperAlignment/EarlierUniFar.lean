import PaperAlignment.EarlierUniEdges

/-! Separated jump entries pay exponential distance decay at every distance. Outside the polynomial window the full jump can be charged directly to the physical remainder. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniFarUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : EarlierDrift}
variable {δ₀ C₀ K' : ℝ} {Y₁ Y₂ : EP → ℝ}

theorem uni_far_time {e : s.Shot y} (d : Board s w N θ M) (hs : Alarm.Thermal.Slender y) :
    3*(d.point e).S ≤ 1 := by
  rw [d.point_time]
  have hr := Real.exp_pos y
  have hh : 3*Real.exp y ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [Real.two_le_pi] : 3 ≤ 2*Real.pi) hr.le).trans hs.2
  exact (mul_le_mul_of_nonneg_left (show (Real.exp y)^2 ≤ Real.exp y by rw [sq]; exact mul_le_of_le_one_right hr.le hs.1)
    (by norm_num : (0:ℝ) ≤ 3)).trans hh

theorem uni_far_estimate {e : s.Shot y} (uσ : σ ≤ 1/100)
    (hs : Alarm.Thermal.Slender y) (hV : 0 ≤ Y) (hR : Real.exp y ≤ R)
    (hS : R ≤ A^2*Real.exp y) (hd : R ≤ dist p.1 p.2)
    (hE : 0 < E) (he : E ≤ 1) (hδ : Real.exp (-(lensDecay q hσ uσ*(R/Real.exp y/10))) ≤ E)
    (hu : EarlierOn p.2 (A^2*Real.exp y) (d.uniJump e i z O)
      (Y/(d.point e).S+d.uniMist e i z hσ uσ O/E)) :
    ‖d.uniRead e i z hσ p O‖ ≤ briefGain q hσ uσ*(3*E*Y+d.uniMist e i z hσ uσ O) := by
  let M₀ := d.uniMist e i z hσ uσ O
  let L₀ := Y/(d.point e).S + M₀/E
  have hm : 0 ≤ M₀ := (d.uni_mist_cost e i z hσ uσ).nonneg O
  obtain ⟨_,hd',hf₀⟩ := d.lens_columns e hσ uσ hs z
  have hf := fun u => (hf₀ u).2
  have ha := (d.point e).positive
  have ht : ‖d.uniJump e i z O‖ *
      Real.exp (-(lensDecay q hσ uσ/2*((A^2*Real.exp y)/Real.exp y/10))) ≤ L₀*E := by
    rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    exact (div_le_iff₀ hE).mp (le_add_of_nonneg_left (by positivity : 0 ≤ Y/(d.point e).S))
  have hh := mild_jump_separation hσ (a:=d.point e) (p:=p) (Real.exp_pos _) hR hS
    (by rw [dist_self];positivity) hd'.le (show 0 ≤ L₀ by unfold L₀; positivity) hE.le he hδ hu hf
    ht hd (d.uni_jump_short e i O z)
  refine hh.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (3*E*Y)) (mul_le_of_le_one_left hm (d.uni_far_time (e:=e) hs)))
    (by unfold briefGain; positivity : 0 ≤ briefGain q hσ uσ)))
  unfold L₀ briefGain
  field_simp
  <;> ring

theorem uni_far_read {e : s.Shot y} (uσ : σ ≤ 1/100)
    (hs : Alarm.Thermal.Slender y) (hV : 0 ≤ Y) (hR : Real.exp y ≤ R)
    (hd : R ≤ dist p.1 p.2)
    (hu : EarlierOn p.2 (A^2*Real.exp y) (d.uniJump e i z O) (Y/(d.point e).S)) :
    let E := Real.exp (-(lensDecay q hσ uσ*(R/Real.exp y/10)))
    ‖d.uniRead e i z hσ p O‖ ≤ briefGain q hσ uσ*(3*E*Y+d.uniMist e i z hσ uσ O) := by
  intro E
  let H := d.uniJump e i z O
  let δ := lensDecay q hσ uσ
  have hr := Real.exp_pos y
  have hd' : 0 < δ := (d.lens_columns e hσ uσ hs z).2.1
  have h₁ := hr.trans_le hR
  by_cases hh : R ≤ A^2*Real.exp y
  · have hE : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hd'.le (by positivity)))
    exact uni_far_estimate (hσ:=hσ) (z:=z) uσ hs hV hR hh hd (Real.exp_pos _) hE le_rfl
      (hu.grow (le_add_of_nonneg_right (div_nonneg ((d.uni_mist_cost e i z hσ uσ).nonneg O)
        (Real.exp_pos _).le)))
  let E' := Real.exp (-(δ*(A^2*Real.exp y/Real.exp y/10)))
  have he : E' ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hp := Real.exp_pos (-(δ*(A^2*Real.exp y/Real.exp y/10)))
  have hb : EarlierOn p.2 (A^2*Real.exp y) H (0/(d.point e).S+d.uniMist e i z hσ uσ O/E') := by
    rw [zero_div,zero_add]
    intro u _
    refine (H.le_opNorm u).trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr ?_) (norm_nonneg _))
    rw [mul_div_cancel_right₀ _ hr.ne']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (half_le_self hd'.le) (by positivity)))) (norm_nonneg _)
  have hc := uni_far_estimate (hσ:=hσ) (z:=z) uσ hs (le_refl 0)
    (le_mul_of_one_le_left hr.le (one_le_pow₀ (by linarith only [s.large] : 1 ≤ A)))
    le_rfl ((le_of_not_ge hh).trans hd) hp he le_rfl hb
  rw [mul_zero,zero_add] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by unfold E; positivity))
    (by unfold briefGain; positivity))


end Board
end Gauge
end Critical.Shield.Method.Vary
end