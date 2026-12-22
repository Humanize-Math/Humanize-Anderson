import PaperAlignment.EarlierFocusedGate
import PaperAlignment.EarlierFocusedTests
import PaperAlignment.EarlierFocusedIterate
import PaperAlignment.EarlierFocusedHistory

/-! The one-sample insertion series is paid solely by old rows, global tails and panel errors. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedMagnitudeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {hi : i ≤ endIndex} {X : TangentV} {b : UnitTorus} {S δ U : ℝ} {w₀ : ℕ → Ω}
local notation "t₀" => s.grid.t (j+1)

def FocusMagnitude (d : Board s w N θ M) (hi : i ≤ endIndex) (X : TangentV)
    (x : UnitTorus) (z : ℕ → Ω) (R S C δ Z ξ : ℝ) (j : ℕ) :=
  let V := passing w A (r₀) X
  let T := d.current hi hi X z
  let a := s.scheduled d.fit d.small hi
  let σ := scaling w A (r₀) X
  earlierFormFee s j V (d.state hi X z j)*Real.exp (-ξ*A) ≤ (s.grid.t (j+1))*Z ∧
  ‖d.earlierFrozenPrefix hi X z j‖*Real.exp (-(δ*(R/(Real.sqrt (s.grid.t (j+1)))/10))) ≤ Z ∧
  ∀ hj : j < s.grid.k, ∀ u : UnitTorus, dist u x ≤ S → ∀ l,
    let f := (m.probes (Real.sqrt (s.grid.t (j+1)))).p l u
    CompactInput (d.room.self_of_nhds.selected hj z f) u (Real.sqrt (s.grid.t (j+1))) ((s.grid.t (j+1))*C) δ ∧
    ‖d.room.self_of_nhds.earlierFocusedOld hj a.bound a.arc z f T‖ ≤ σ*((s.grid.t (j+1))*Z)

theorem earlier_focus_magnitude {hi : i ≤ endIndex} {X : TangentV} {e : s.Shot y}
    (g : d.RateGates e b z z' U K F G L c ξ) (hU : 0 ≤ U) (hv : w₀ = z ∨ w₀ = z')
    (hH : H.card ≤ n)
    (h : simultaneousCharges s x y (Finset.Ico (ind i) (obs)) H (fun _ => 0) (d.inserted hi X w₀))
    (hR : Real.exp y ≤ R) (hS : 1200^n*R ≤ S) (hA : S ≤ A^3*Real.exp y)
    (hZ : 0 ≤ Z) (hδ : 0 ≤ δ) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (h₁ : d.EarlierProbeState (y:=y) i hi X w₀)
    (h₂ : ∀ j ∈ H, d.FocusMagnitude hi X x w₀ R S C δ Z ξ j) :
    let T := (1+n*focusMultiplier q.setup.M G L (focusFactor C))^n*Z
    innerCharge s x R (Finset.Ico (ind i) (obs)) (fun _ => 0) (d.inserted hi X w₀) ≤ T ∧
    ∀ j ≤ s.grid.firstFace y, EarlierOn x R (d.earlierFrozenPrefix hi X w₀ j) T := by
  intro T
  have hm := q.setup.nonneg
  have hr := Real.exp_pos y
  have hr' := hr.trans_le hR
  have hc : 0 ≤ focusFactor C := by unfold focusFactor; positivity
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  suffices hh : innerCharge s x R (Finset.Ico (ind i) (obs)) (fun _ => 0) (d.inserted hi X w₀) ≤ T ∧
      ∀ j ≤ s.grid.firstFace y, EarlierOn x R
        (focusPart s (ind i) j (d.inserted hi X w₀) - focusPart s (ind i) j (fun _ => 0)) T by
    refine ⟨hh.1,fun j hj => ?_⟩
    simpa only [focusPart_zero,sub_zero] using hh.2 j hj
  apply h.iterate hH hr' hS hA hZ (C:=focusMultiplier q.setup.M G L (focusFactor C))
    (by unfold focusMultiplier; positivity)
  intro j hj hj₀ hj₁ r hr₀ hr₁ D hD hT
  rw [focusPart_zero,sub_zero] at hT
  obtain ⟨hF,he,ho⟩ := h₂ j hj
  have hp := g j hj₁ b (by rw [dist_self]; positivity)
  have ht := s.grid.pos (j+1)
  have hw := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at hw
  rw [RealAxis.HeatSymbol.time,neg_neg] at hw
  have hw' : Real.sqrt (s.grid.t (j+1)) ≤ r := le_trans
    (Real.sqrt_le_iff.mpr ⟨hr.le,(s.grid.increasing hj₁ e.bound).trans hw⟩) (hR.trans hr₀)
  have hv' : d.room.self_of_nhds.Panel (hj₁.trans_le e.bound) w₀ A F (Real.exp (-ξ*A)) := by
    rcases hv with rfl | rfl
    · exact hp.left
    exact hp.right
  refine earlier_focus_single_gate (v:=passing w A (r₀) X) (V:=d.state hi X w₀ j) hv' hp.probes hp.cutoff hp.threshold hc hD hZ hw' hF ?_
  intro u hu l f
  obtain ⟨hf,ho'⟩ := ho (hj₁.trans_le e.bound) u (by linarith only [hu,hr₁,hr₀,hr']) l
  rw [h₁ j (Finset.mem_Ico.mpr ⟨hj₀,hj₁⟩) (hj₁.trans_le e.bound) f]
  refine focus_bound_single (R:=1200*r) (C:=C) (x:=x) (a:=u) ht hσ (Real.sqrt_pos.mpr ht)
    (by linarith only [hr₀,hr']) (by rw [dist_comm];linarith only [hu])
    hδ hD hZ hf hT ?_ ho'
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hr₀,hr'])
      (Real.sqrt_nonneg _)) (by norm_num)) hδ))) (norm_nonneg _)).trans he

#print axioms earlier_focus_magnitude

end Board
end Gauge
end Critical.Shield.Method.Vary