import PaperAlignment.EarlierUniSigned

/-! Separated entries and local changes on the full linear perturbation spaces of the two environments. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniEdgesUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem uni_mist_scale {e : s.Shot y} (hτ : 0 < σ) (huτ : σ ≤ 1/100)
    (hs : Alarm.Thermal.Slender y) (hY : 0 ≤ Y) (hh : d.uniMist e i z hτ huτ O ≤ Y*E) (hE : 0 ≤ E) :
    ‖d.uniJump e i z O‖ *
      Real.exp (-(lensDecay q hτ huτ/2*((A^2*Real.exp y)/Real.exp y/10))) ≤ Y/(d.point e).S*E := by
  rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  exact hh.trans (mul_le_mul_of_nonneg_right (le_div_iff₀ (d.point e).positive |>.mpr
    (mul_le_of_le_one_right hY (d.earlier_columns e hs z).2.2.1)) hE)

theorem uni_jump_short (d : Board s w N θ M) (e : s.Shot y) (i : ℕ)
    (O : EP) (z : ℕ → Ω) : ShortJump (Real.exp y) (d.uniJump e i z O) := by
  have ht := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht
  change ShortJump (Real.exp y) (-d.uniPrefix i z O (obs))
  rw [←neg_one_smul ℝ (d.uniPrefix i z O (obs))]
  intro x R f hf
  refine ShortJump.smul (r:=Real.exp y) (earlier_short_jump_sum s (d.uniRate z O)
    (Finset.Ico (ind i) (s.grid.firstFace y)) ?_) (-1:ℝ) hf
  intro j hj
  exact Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,
    (s.grid.increasing (Finset.mem_Ico.mp hj).2 e.bound).trans ht⟩

theorem uni_edge_separated {e : s.Shot y} (hτ : 0 < σ) (huτ : σ ≤ 1/100)
    (hs : Alarm.Thermal.Slender y) (hY : 0 ≤ Y)
    (hR : Real.exp y ≤ R) (hS : R ≤ A^2*Real.exp y) (hd : R ≤ dist p.1 p.2)
    (hE : 0 ≤ E) (he : E ≤ 1) (hδ : Real.exp (-(lensDecay q hτ huτ*(R/Real.exp y/10))) ≤ E)
    (hu : EarlierOn p.2 (A^2*Real.exp y) (d.uniJump e i z O) (Y/(d.point e).S))
    (ht : d.uniMist e i z hτ huτ O ≤ Y*E) :
    ‖d.uniRead e i z hτ p O‖ ≤ 9*(lensRawC q hτ huτ)^2*Y*E := by
  obtain ⟨_,hd',hf₀⟩ := d.lens_columns e hτ huτ hs z
  have hf := fun u => (hf₀ u).2
  have ha := (d.point e).positive
  have hh := mild_jump_separation hτ (a:=d.point e) (p:=p) (Real.exp_pos _) hR hS
    (by rw [dist_self];positivity) hd'.le (by positivity) hE he hδ hu hf
    (uni_mist_scale hτ huτ (e:=e) hs hY ht hE) hd (d.uni_jump_short e i O z)
  rw [mul_div_cancel₀ _ ha.ne'] at hh
  exact hh

theorem uni_edge_local {e : s.Shot y} {V : Input} (hτ : 0 < σ) (huτ : σ ≤ 1/100)
    (hY : 0 ≤ Y) (hR : 0 ≤ R) (hS : R ≤ A^2*Real.exp y)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hE : 0 ≤ E) (he : E ≤ 1)
    (hδ : Real.exp (-(lensDecay q hτ huτ*(R/Real.exp y/10))) ≤ E)
    (hγ : Real.exp (-(γ/2*(U/Real.exp y))) ≤ E) (hd : dist p.1 p.2 ≤ U/240)
    (hn : d.MildNearInputs e hτ V p.1 U (D*Real.exp (-(γ*(U/Real.exp y)))) z z')
    (h₁ : EarlierOn p.2 (A^2*Real.exp y) (d.uniJump e i z O) (Y/(d.point e).S) ∧
      d.uniMist e i z hτ huτ O ≤ Y*E)
    (h₂ : EarlierOn p.2 (A^2*Real.exp y) (d.uniJump e i z' O') (Y/(d.point e).S) ∧
      d.uniMist e i z' hτ huτ O' ≤ Y*E)
    (hm : EarlierOn p.2 R (d.uniJump e i z' O' - d.uniJump e i z O)
      (K*(Y/(d.point e).S*E))) :
    ‖d.uniRead e i z hτ p O - d.uniRead e i z' hτ p O'‖ ≤ focusJumpChange (lensRawC q hτ huτ) D K*Y*E := by
  obtain ⟨hs,hU,_,_,hp,_⟩ := hn
  obtain ⟨_,hd',hf₀⟩ := d.lens_columns e hτ huτ hs z
  have hf := fun u => (hf₀ u).2
  have hg := fun u => ((d.lens_columns e hτ huτ hs z').2.2 u).2
  have ha := (d.point e).positive
  have hh := mild_jump_twin hτ (a:=d.point e) (p:=p) (Real.exp_pos _) hR hS
    (by rw [dist_self];positivity) hd'.le (by positivity) hD hK hE he hγ hδ h₁.1 h₂.1
    hm hf hg (fun u hu => (hp u (by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · rw [dist_self]; positivity
      exact hd)).trans_eq (by ring))
    (uni_mist_scale hτ huτ (e:=e) hs hY h₁.2 hE) (uni_mist_scale hτ huτ (e:=e) hs hY h₂.2 hE)
  rw [mul_div_cancel₀ _ ha.ne'] at hh
  rw [norm_sub_rev]
  exact hh


end Board
end Gauge
end Critical.Shield.Method.Vary
end