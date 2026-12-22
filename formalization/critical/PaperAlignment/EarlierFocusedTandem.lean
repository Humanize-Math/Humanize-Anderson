import PaperAlignment.EarlierFocusedMagnitude

/-! Two actual activation lists are compared through their common ordered union. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedTandemUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
set_option Elab.async false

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


variable {hi : i ≤ endIndex} {X : TangentV} {b : UnitTorus} {S δ U T ω : ℝ}
local notation "t₀" => s.grid.t (j+1)

def FocusTandem (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (x : UnitTorus) (z z' : ℕ → Ω) (T S C δ Z ξ E ω : ℝ) (j : ℕ) :=
  let V := passing w A (r₀) X
  let a := s.scheduled d.fit d.small hi
  let σ := scaling w A (r₀) X
  let cost := fun w₀ => earlierFormFee s j V (d.state hi X w₀ j)*Real.exp (-ξ*A)
  let tail := fun w₀ => ‖d.earlierFrozenPrefix hi X w₀ j‖*Real.exp (-(δ/2*(S/(Real.sqrt (s.grid.t (j+1)))/10)))
  cost z ≤ (s.grid.t (j+1))*(Z*E) ∧ cost z' ≤ (s.grid.t (j+1))*(Z*E) ∧
  tail z ≤ Z*E ∧ tail z' ≤ Z*E ∧
  ∀ hj : j < s.grid.k, ∀ u : UnitTorus, dist u x ≤ T → ∀ l,
    let f := (m.probes (Real.sqrt (s.grid.t (j+1)))).p l u
    let g := fun w₀ => d.room.self_of_nhds.selected hj w₀ f
    let old := fun w₀ => d.room.self_of_nhds.earlierFocusedOld hj a.bound a.arc w₀ f (d.current hi hi X w₀)
    CompactInput (g z) u (Real.sqrt (s.grid.t (j+1))) ((s.grid.t (j+1))*C) δ ∧
    CompactInput (g z') u (Real.sqrt (s.grid.t (j+1))) ((s.grid.t (j+1))*C) δ ∧
    ‖g z-g z'‖ ≤ (s.grid.t (j+1))*C*Real.exp (-(ω*1)) ∧
    ‖old z-old z'‖ ≤ σ*((s.grid.t (j+1))*(Z*E)) ∧ ‖old z'‖ ≤ σ*((s.grid.t (j+1))*Z)

theorem earlier_focus_tandem {hi : i ≤ endIndex} {X : TangentV} {e : s.Shot y}
    (g : d.RateGates e b z z' U K F G L c ξ) (hb : dist x b ≤ U/4) (hU : T ≤ U/4)
    (hH : H.card ≤ n)
    (h : simultaneousCharges s x y (Finset.Ico (ind i) (obs)) H (d.inserted hi X z) (d.inserted hi X z'))
    (hR : Real.exp y ≤ R) (hT : 1200^n*R ≤ T) (hS : T ≤ S) (hA : S ≤ A^3*Real.exp y)
    (hZ : 0 ≤ Z) (hδ : 0 ≤ δ) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (hE : E ≤ 1) (hc : 1/c ≤ E) (hw : Real.exp (-(ω/2*1)) ≤ E)
    (hw' : Real.exp (-(δ*(1200*R/Real.exp y/10))) ≤ E)
    (h₁ : d.EarlierProbeState (y:=y) i hi X z)
    (h₂ : d.EarlierProbeState (y:=y) i hi X z')
    (h₃ : ∀ j ≤ s.grid.firstFace y, EarlierOn x S (d.earlierFrozenPrefix hi X z j) Z)
    (h₄ : ∀ j ≤ s.grid.firstFace y, EarlierOn x S (d.earlierFrozenPrefix hi X z' j) Z)
    (h₅ : ∀ j ∈ H, d.FocusTandem hi X x z z' T S C δ Z ξ E ω j) :
    let V := (1+n*focusPairMultiplier q.setup.M G L (focusFactor C))^n*(Z*E)
    innerCharge s x R (Finset.Ico (ind i) (obs)) (d.inserted hi X z) (d.inserted hi X z') ≤ V ∧
    ∀ j ≤ s.grid.firstFace y, EarlierOn x R
      (d.earlierFrozenPrefix hi X z' j - d.earlierFrozenPrefix hi X z j) V := by
  have hm := q.setup.nonneg
  have hr := Real.exp_pos y
  have hr' := hr.trans_le hR
  have he := (Real.exp_pos _).le.trans hw
  have hC : 0 ≤ focusFactor C := by unfold focusFactor; positivity
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  apply h.iterate hH hr' hT (hS.trans hA) (mul_nonneg hZ he)
    (C:=focusPairMultiplier q.setup.M G L (focusFactor C))
    (by unfold focusPairMultiplier; positivity)
  intro j hj hj₀ hj₁ r hr₀ hr₁ D hD hP
  obtain ⟨hF,hF',ht₁,ht₂,ho⟩ := h₅ j hj
  have ht := s.grid.pos (j+1)
  have hy := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at hy
  rw [RealAxis.HeatSymbol.time,neg_neg] at hy
  have hy' : Real.sqrt (s.grid.t (j+1)) ≤ Real.exp y :=
    Real.sqrt_le_iff.mpr ⟨hr.le,(s.grid.increasing hj₁ e.bound).trans hy⟩
  have hp (u : UnitTorus) (hu : dist u x ≤ 2*r) := g j hj₁ u (by
    linarith only [hu,hb,hU,hr₀,hr₁,hr',dist_triangle u x b])
  refine earlier_focus_pair_gate (v:=passing w A (r₀) X) (V:=d.state hi X z j) (V':=d.state hi X z' j) hp hC hD hZ hc (hy'.trans (hR.trans hr₀)) hF hF' ?_
  intro u hu l f
  obtain ⟨hf,hf',hd,hd₁,hd₂⟩ := ho (hj₁.trans_le e.bound) u
    (by linarith only [hu,hr₁,hr₀,hr']) l
  have hj' := Finset.mem_Ico.mpr ⟨hj₀,hj₁⟩
  rw [h₁ j hj' (hj₁.trans_le e.bound) f,h₂ j hj' (hj₁.trans_le e.bound) f]
  refine focus_bound_twin (R:=1200*r) (C:=C) (x:=x) (a:=u) (γ:=ω) (V:=1) ht hσ (Real.sqrt_pos.mpr ht)
    (by linarith only [hr₀,hr']) (hr₁.trans hS) (by rw [dist_comm];linarith only [hu])
    hδ hD hZ hE hf hf' hd hP (h₃ j hj₁.le) (h₄ j hj₁.le) ht₁ ht₂ hw ?_ hd₁ hd₂
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ?_ (by norm_num)) hδ))) hw'
  exact div_le_div₀ (by linarith only [hr',hr₀] : 0 ≤ 1200*r) (mul_le_mul_of_nonneg_left hr₀ (by norm_num))
    (Real.sqrt_pos.mpr ht) hy'

#print axioms earlier_focus_tandem

end Board
end Gauge
end Critical.Shield.Method.Vary