import Critical.TransitFrozenSupport
import Critical.TransitFixedFilter
import Critical.TransitHeatSample
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedReturnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} (h : s.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) {a : HeatSymbol} (ha : Above h.symbol a)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2)

local notation "t₀" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "c₀" => h.frozenFace hj

variable {i : ℕ} (hi : i < s.grid.k) {x : UnitTorus} {R C D₀ κ ε F J₀ : ℝ}
local notation "d₀" => h.frozenFace hi
local notation "t₁" => s.grid.t (i+1)
local notation "h₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "h₁₆" => Shot.warm_pos (s.grid.pos (i+1))

open Shot.Backheat

/-- The change of reference at the larger scale can be combined with the
usual comparison between two physical layers. -/
def bridge (a : HeatSymbol) :=
  ((c₀).b.V z - (d₀).b.V z) + (Screen.corr a (t₀) - (d₀).a.L (d₀).s)

theorem bridge_eq : bridge h hj z hi a =
    increment (c₀) (d₀) z + shift (a:=a) h (j:=j) := by
  have he : (c₀).a.L (c₀).s = Screen.corr h.symbol (t₀) := by
    rw [← (c₀).corr_eq,h.frozen_time hj]; rfl
  rw [bridge,increment,he,shift]
  abel

theorem adjusted_green : (c₀).G z (adjusted h hj z ha f) = green h hj z ha f :=
  congrArg (fun u : UnitTorusDomain => (u:UnitTorusL2)) (adjusted_lift h hj z ha f)

theorem returned_eq :
    returned (c₀) (d₀) z (adjusted h hj z ha f) =
    f - bridge h hj z hi a (green h hj z ha f) := by
  rw [returned,adjusted_green,bridge_eq,ContinuousLinearMap.add_apply,adjusted]
  abel

theorem approximation (he : 0 ≤ ε)
    (hr : Local.Ritz a (h.frozenLayer j z) (t₀) ε (testing R x) Set.univ f) :
    ∃ u : UnitTorusDomain, Screen.Supported u (testing R x) ∧
      ‖green h hj z ha f - (u:UnitTorusL2)‖ ≤ t₀*Real.sqrt (ε/(δ₀)) := by
  have hs : ∀ u v : UnitTorusDomain,
      ⟪h.frozenLayer j z u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),h.frozenLayer j z v⟫_ℂ :=
    (h.frozenStage j).symmetric (restore W z)
  have hδ : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  have hu := hr.approx (v:=vector h hj z ha f) (s.grid.pos _) hδ
    he (lower h hj z ha) hs (solved h hj z ha f)
  simpa only [vector] using hu

def loss (a : HeatSymbol) (R D κ ε F J : ℝ) :=
  let Z := t₀ * Real.sqrt (ε/(δ₀))
  J + (‖bridge h hj z hi a‖ * Z +
    (corrLoss D κ R (Real.sqrt t₀) + corrLoss D κ R (Real.sqrt t₁))*(F+Z))

private theorem accurate {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hc : HeatControl D₀ κ)
    (ht : Real.sqrt t₀ ≤ 1) (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1)
    (hR : 0 < R) {u : UnitTorusL2} (hu : Confined x R u) :
    CloseTo x (4*R) (corrLoss D₀ κ R (Real.sqrt t₀) * ‖u‖)
      (Screen.corr (matrixHeat G hG) (t₀) u) := by
  have hh := hc hG (Real.sqrt_pos.mpr (s.grid.pos _)) ht hp hR hu
  rw [Real.sq_sqrt (s.grid.pos _).le] at hh
  exact hh

variable {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem close_return (h₀ : Above h.symbol (matrixHeat G hG))
    (hc : HeatControl D₀ κ) (hd : 0 ≤ D₀)
    (ht : Real.sqrt t₀ ≤ 1) (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1)
    (hij : i ≤ j) (hR : Real.sqrt t₀ ≤ R) {f : UnitTorusL2}
    (he : 0 ≤ ε) (hf : CloseTo x (4*R) J₀ f)
    (hr : Local.Ritz (matrixHeat G hG) (h.frozenLayer j z) (t₀) ε (testing R x) Set.univ f)
    (hg : ‖green h hj z h₀ f‖ ≤ F) :
    CloseTo x (4*R) (loss h hj z hi (matrixHeat G hG) R D₀ κ ε F J₀)
      (returned (c₀) (d₀) z (adjusted h hj z h₀ f)) := by
  obtain ⟨u,hu,hu'⟩ := approximation h hj z h₀ f he hr
  let Z := t₀ * Real.sqrt (ε/(δ₀))
  have he' : ‖green h hj z h₀ f - (u:UnitTorusL2)‖ ≤ Z := hu'
  have hu₀ : ‖(u:UnitTorusL2)‖ ≤ F+Z := by
    have hh := (norm_add_le _ _).trans (add_le_add hg ((norm_sub_rev _ _).le.trans he'))
    rwa [add_sub_cancel] at hh
  have hu₁ : Confined x R (u:UnitTorusL2) := by
    filter_upwards [hu] with y hy
    intro hy'
    exact hy (fun hdist => (not_le.mpr hy') hdist)
  have h₁ := (Real.sqrt_pos.mpr (s.grid.pos _)).trans_le hR
  have h₂ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hij) hj)
  have hh := (accurate (s:=s) (j:=j) hG hc ht hp h₁ hu₁).sub
    (accurate (s:=s) (j:=i) h.cube hc (h₂.trans ht)
      ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans hp) h₁ hu₁)
  have hs' := frozen_patch_support h z hij hj hu₁
  have hk : CloseTo x (4*R)
      ((corrLoss D₀ κ R (Real.sqrt t₀)+corrLoss D₀ κ R (Real.sqrt t₁))*(F+Z))
      (bridge h hj z hi (matrixHeat G hG) (u:UnitTorusL2)) := by
    let V := (c₀).b.V z - (d₀).b.V z
    have hm : CloseTo x (4*R) 0 (V (u:UnitTorusL2)) :=
      ⟨V (u:UnitTorusL2),hs'.mono (by linarith only [hR,h₁]),by rw [sub_self,norm_zero]⟩
    rw [bridge,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ← (d₀).corr_eq,h.frozen_time hi]
    refine (hm.add hh).mono le_rfl ?_
    rw [zero_add,← add_mul]
    exact mul_le_mul_of_nonneg_left hu₀ (by unfold corrLoss; positivity)
  rw [returned_eq]
  exact hf.sub (hk.nearby he' le_rfl)

end Reference
end Critical.Shield.Frozen
