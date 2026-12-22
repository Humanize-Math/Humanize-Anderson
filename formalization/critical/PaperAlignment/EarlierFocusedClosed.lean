import PaperAlignment.EarlierFocusedRelative
import PaperAlignment.EarlierFocusedEvents

/-! Closure of both actual insertion recursions on the same pair of samples and at the same old boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedClosedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000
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


variable {hi : i ≤ endIndex} {X : TangentV} {T δ U α ω C' J₀ L₀ κ₀ γ₀ δ₀ C₀ : ℝ} {b : UnitTorus}
local notation "n₀" => (⌊A⌋₊:ℝ)

def focusGrowth (M G L C : ℝ) (n : ℕ) :=
  (1+(2*n:ℕ)*focusMultiplier M G L (focusFactor C))^(2*n)

def focusChange (M G L C : ℝ) (n : ℕ) :=
  (1+(2*n:ℕ)*focusPairMultiplier M G L (focusFactor C))^(2*n)

theorem earlier_focus_closed {hi : i ≤ endIndex} {X : TangentV} {e : s.Shot y}
    (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1))
    (hU : U ≤ A^2*Real.exp y) (hb : dist b x ≤ U/960)
    (hR : Real.exp y ≤ R) (hT : 1200^(2*n)*R ≤ U/960)
    (hδ : 0 ≤ δ) (hκ : 0 < κ) (hδ₀ : 0 ≤ δ₀) (hκ₀ : 0 < κ₀)
    (hE : 0 < E) (hd : α ≤ E) (hE' : E ≤ 1) (hc : 1/c ≤ E)
    (hw : Real.exp (-(ω/2*1)) ≤ E) (hw' : Real.exp (-(δ*(1200*R/Real.exp y/10))) ≤ E)
    (hZ : 0 ≤ Z) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (g : d.RateGates e b z z' U K F G L c ξ)
    (h : d.room.self_of_nhds.EarlierFocusedWindow (obs) b z z' U K' C δ (C'*Real.exp (-ω)))
    (h' : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ L₀ κ₀ γ₀)
    (h₁ : ∀ v, v = z ∨ v = z' →
      d.room.self_of_nhds.Vacant v x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)) ∧
      d.EarlierProbeState (y:=y) i hi X v ∧
      d.focusAbsolute hi X x v (Real.exp y) L₀ κ₀ γ₀ ≤ Z ∧
      ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
        d.focusTail hi X v δ₀ ξ j ≤ Z ∧ d.focusTail hi X v (δ/2) ξ j ≤ Z*E)
    (h₂ : d.focusRelative hi X x b z z' (Real.exp y) U Y κ γ E ≤ Z)
    (h₃ : d.EarlierActiveList hi X x y z z' n U Y κ γ α) :
    let V := focusGrowth q.setup.M G L C₀ n*Z
    let V' := focusChange q.setup.M G L (max C C') n*(V*E)
    (∀ v, v = z ∨ v = z' → ∀ j ≤ s.grid.firstFace y,
      EarlierOn x (A^2*Real.exp y) (d.earlierFrozenPrefix hi X v j) V) ∧
    d.changeCharge hi X x R y z z' ≤ V' ∧
    ∀ j ≤ s.grid.firstFace y, EarlierOn x R
      (d.earlierFrozenPrefix hi X z' j - d.earlierFrozenPrefix hi X z j) V' := by
  intro V V'
  obtain ⟨H,hH,hI,hh,hq,hq₁,hq₂⟩ := h₃
  have hm := q.setup.nonneg
  have hU₀ : 0 ≤ U := by linarith only [dist_nonneg (x:=b) (y:=x),hb]
  have hN : Z ≤ V := le_mul_of_one_le_left hZ (one_le_pow₀ (le_add_of_nonneg_right
    (by unfold focusMultiplier focusFactor; positivity)))
  have hS : A^2*Real.exp y ≤ A^3*Real.exp y := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [hA] : 1 ≤ A) (by decide)) (Real.exp_pos _).le
  have hR₀ := le_mul_of_one_le_left (Real.exp_pos y).le (one_le_pow₀ (by linarith only [hA] : 1 ≤ A) (n:=2))
  have hS₀ : 1200^(2*n)*(A^2*Real.exp y) ≤ A^3*Real.exp y :=
    (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)
  have hz := h₁ z (Or.inl rfl)
  have hz' := h₁ z' (Or.inr rfl)
  have hsingle (v) (hv : v = z ∨ v = z') : ∀ j ≤ s.grid.firstFace y,
      EarlierOn x (A^2*Real.exp y) (d.earlierFrozenPrefix hi X v j) V := by
    have hqv : simultaneousCharges s x y (Finset.Ico (ind i) (obs)) H (fun _ => 0) (d.inserted hi X v) := by
      rcases hv with rfl | rfl
      · exact hq₁
      exact hq₂
    exact (earlier_focus_magnitude g hU₀ hv hH hqv hR₀ hS₀ le_rfl hZ hδ₀ hg hl
      (h₁ v hv).2.1 (fun j hj => earlier_focus_absolute (e:=e) hA hu hJ hk hz.1 hz'.1
        hv hδ₀ hκ₀ h' (hI hj) (hh j hj).1 ((h₁ v hv).2.2.2 j (hI hj)).1 (h₁ v hv).2.2.1)).2
  have hu₀ : U/960 ≤ A^2*Real.exp y := by linarith only [hU,hU₀]
  refine ⟨hsingle,earlier_focus_tandem g
    (by rw [dist_comm];linarith only [hb,hU₀]) (by linarith only [hU₀] : U/960 ≤ U/4)
    hH hq hR hT hu₀ hS (hZ.trans hN) hδ hg hl hE' hc hw hw'
    hz.2.1 hz'.2.1 (hsingle z (Or.inl rfl)) (hsingle z' (Or.inr rfl)) ?_⟩
  intro j hj
  have h₄ := mul_le_mul_of_nonneg_right hN hE.le
  exact earlier_focus_relative (e:=e) (by linarith only [hA]) hb le_rfl (hu₀.trans hS)
    hδ hκ hE hd hE' h (Finset.mem_Ico.mp (hI hj)).2 (hh j hj).2
    ((hz.2.2.2 j (hI hj)).2.trans h₄) ((hz'.2.2.2 j (hI hj)).2.trans h₄) (h₂.trans hN)

#print axioms earlier_focus_closed

theorem EarlierFocusSelected.close {hk₀ : k < endIndex} {ν : ℝ} {X : TangentV} {e : s.Shot y}
    (hsel : d.EarlierFocusSelected hk₀ X e ν n b z z' U Y κ γ α)
    (p : PT) (hx : x ∈ ({p.1,p.2} : Set UnitTorus))
    (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1))
    (hU : U ≤ A^2*Real.exp y) (hb : dist b x ≤ U/960)
    (hR : Real.exp y ≤ R) (hT : 1200^(2*n)*R ≤ U/960)
    (hδ : 0 ≤ δ) (hκ : 0 < κ) (hδ₀ : 0 ≤ δ₀) (hκ₀ : 0 < κ₀)
    (hE : 0 < E) (hd : α ≤ E) (hE' : E ≤ 1) (hc : 1/c ≤ E)
    (hw : Real.exp (-(ω/2*1)) ≤ E) (hw' : Real.exp (-(δ*(1200*R/Real.exp y/10))) ≤ E)
    (hZ : 0 ≤ Z) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (g : d.RateGates e b z z' U K F G L c ξ)
    (h : d.room.self_of_nhds.EarlierFocusedWindow (obs) b z z' U K' C δ (C'*Real.exp (-ω)))
    (h' : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ L₀ κ₀ γ₀)
    (hcost : ∀ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower ν) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) a.val).trans hk₀.le
      (∀ v, v = z ∨ v = z' →
        d.focusAbsolute hi X x v (Real.exp y) L₀ κ₀ γ₀ ≤ Z ∧
        ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
          d.focusTail hi X v δ₀ ξ j ≤ Z ∧ d.focusTail hi X v (δ/2) ξ j ≤ Z*E) ∧
      d.focusRelative hi X x b z z' (Real.exp y) U Y κ γ E ≤ Z) :
    ∃ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower ν) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) a.val).trans hk₀.le
      let V := focusGrowth q.setup.M G L C₀ n*Z
      let V' := focusChange q.setup.M G L (max C C') n*(V*E)
      Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad i ∧
      rad i ≤ Real.exp y/(n₀)^ν ∧
      d.changeCharge hi X x R y z z' ≤ V' ∧
      (∀ j ≤ s.grid.firstFace y, EarlierOn x R
        (d.earlierFrozenPrefix hi X z' j - d.earlierFrozenPrefix hi X z j) V') ∧
      ∀ v, v = z ∨ v = z' →
        (∀ j ≤ s.grid.firstFace y, EarlierOn x (A^2*Real.exp y) (d.earlierFrozenPrefix hi X v j) V) ∧
        ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
          Reading.report (d.point e).positive (d.pointRow e hl X v) p =
          d.pointOld e hi X v p - Reading.jump (d.point e) v
            (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
            ∑ j ∈ Finset.Ico i l, Reading.report (d.point e).positive (d.pointMotion e j X v) p := by
  obtain ⟨a,hlo,hhi,hact,hterms⟩ := hsel p
  have hc' := earlier_focus_closed hA hn hu hJ hk hU hb hR hT hδ hκ hδ₀ hκ₀
    hE hd hE' hc hw hw' hZ hg hl g h h'
    (fun v hv => ⟨(hterms v hv).2.1 x hx,(hterms v hv).2.2.1,(hcost a).1 v hv⟩)
    (hcost a).2 (hact x hx hb)
  exact ⟨a,hlo,hhi,hc'.2.1,hc'.2.2,fun v hv => ⟨hc'.1 v hv,(hterms v hv).2.2.2⟩⟩

#print axioms EarlierFocusSelected.close

end Board
end Gauge
end Critical.Shield.Method.Vary