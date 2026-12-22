import PaperAlignment.EarlierFocusedUniform
import PaperAlignment.EarlierFocusedDecay

/-! Apply the normalized costs at a single gap, simultaneously for both samples and all motion cutoffs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedTwinsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {ν J₀ C₀ C' ω α : ℝ} {hk₀ : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)

def FocusRealized (d : Board s w N θ M) (e : s.Shot y) (hk₀ : k < endIndex) (X : TangentV)
    (ν : ℝ) (n : ℕ) (p : PT) (x : UnitTorus) (z z' : ℕ → Ω) (R E Z G L C₀ C₁ : ℝ) :=
  ∃ a : Fin (2*(2*n)+1),
    let i := candidate θ (chosenPower ν) k a
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) a.val).trans hk₀.le
    let V := focusGrowth q.setup.M G L C₀ n*(Z/(scaling w A (r₀) X*(Real.exp y)^2))
    let V' := focusChange q.setup.M G L C₁ n*(V*E)
    Real.exp y/(n₀)^(largePower θ (chosenPower ν) (2*n)) ≤ rad i ∧
    rad i ≤ Real.exp y/(n₀)^ν ∧
    d.changeCharge hi X x R y z z' ≤ V' ∧
    (∀ j ≤ s.grid.firstFace y, EarlierOn x R
      (d.earlierFrozenPrefix hi X z' j - d.earlierFrozenPrefix hi X z j) V') ∧
    ∀ v, v = z ∨ v = z' →
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), d.room.self_of_nhds.Vacant v u
        (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
      (∀ j ≤ s.grid.firstFace y, EarlierOn x (A^2*Real.exp y) (d.earlierFrozenPrefix hi X v j) V) ∧
      ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
        Reading.report (d.point e).positive (d.pointRow e hl X v) p =
        d.pointOld e hi X v p - Reading.jump (d.point e) v
          (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
          ∑ j ∈ Finset.Ico i l, Reading.report (d.point e).positive (d.pointMotion e j X v) p

theorem earlier_focus_commit {hk₀ : k < endIndex} {e : s.Shot y} {X : TangentV}
    (hsel : d.EarlierFocusSelected hk₀ X e ν n b z z' U g.L g.κ g.γ α)
    (p : PT) (hx : x ∈ ({p.1,p.2} : Set UnitTorus))
    (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1))
    (hU : U ≤ A^2*Real.exp y) (hb : dist b x ≤ U/960)
    (hR : Real.exp y ≤ R) (hT : 1200^(2*n)*R ≤ U/960)
    (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀)
    (hE : 0 < E) (hd : α ≤ E) (hE' : E ≤ 1) (hc : 1/c ≤ E)
    (hw : Real.exp (-(ω/2*1)) ≤ E) (hw' : Real.exp (-(δ*(1200*R/Real.exp y/10))) ≤ E)
    (hg : 0 ≤ G) (hl : 0 ≤ L)
    (hp : d.RateGates e b z z' U K F G L c ξ)
    (h : d.room.self_of_nhds.EarlierFocusedWindow (obs) b z z' U K' C δ (C'*Real.exp (-ω)))
    (h' : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (hcost : ∀ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower ν) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk₀.le
      d.FocusPaid y hi X x b z z' U δ₀ δ ξ E a g Z) :
    d.FocusRealized e hk₀ X ν n p x z z' R E Z G L C₀ (max C C') := by
  obtain ⟨j,hlo,hhi,hact,hterms⟩ := hsel p
  have hc' := earlier_focus_closed hA hn hu hJ hk hU hb hR hT hδ g.hκ hδ₀ a.hκ
    hE hd hE' hc hw hw' (hcost j).1 hg hl hp h h'
    (fun v hv => ⟨(hterms v hv).2.1 x hx,(hterms v hv).2.2.1,(hcost j).2.1 v hv⟩)
    (hcost j).2.2 (hact x hx hb)
  exact ⟨j,hlo,hhi,hc'.2.1,hc'.2.2,fun v hv =>
    ⟨(hterms v hv).2.1,hc'.1 v hv,(hterms v hv).2.2.2⟩⟩

local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))

def FocusTwins (d : Board s w N θ M) (e : s.Shot y) (hk₀ : k < endIndex) (X : TangentV)
    (ν : ℝ) (n : ℕ) (p : PT) (x b : UnitTorus) (U E Z G L C₀ C₁ : ℝ)
    (D D' : Set (ℕ → Ω)) :=
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let μ := (twins W (testing U b)).restrict (S ×ˢ S)
  ∃ V : pairμ → ℝ, Bound μ 128 V Z ∧
    ∀ᵐ z ∂μ, z.1 ∈ d.good → z.2 ∈ d.good →
      z.1 ∉ D → z.2 ∉ D → z.1 ∉ D' → z.2 ∉ D' →
      d.FocusRealized e hk₀ X ν n p x z.1 z.2 (U/focusDivisor n) E (V z) G L C₀ C₁

theorem earlier_focus_twins {hk₀ : k < endIndex} {e : s.Shot y} {X : TangentV}
    {D D' : Set (ℕ → Ω)} {D₀ : ℝ}
    (p : PT) (hx : x ∈ ({p.1,p.2} : Set UnitTorus))
    (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1))
    (hU : U ≤ A^2*Real.exp y) (hb : dist b x ≤ U/960)
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (hg : 0 ≤ G) (hl : 0 ≤ L) (hγ : 0 < γ) (hα : 0 < α)
    (hD : D₀*Real.exp y ≤ U) (hV : focusDivisor n*Real.exp y ≤ U)
    (hp : d.RateWindow e D' D₀ G L α K F)
    (hf : ∀ {z z' c ξ}, d.RateGates e b z z' U K F G L c ξ →
      d.RateGates e b z z' U K F G L c (Room.focusedExponent m))
    (hw : ∀ᵐ z ∂twins W (testing U b),
      d.room.self_of_nhds.EarlierFocusedWindow (obs) b z.1 z.2 U K' C δ (C'*Real.exp (-(γ*(U/Real.exp y)))))
    (ht : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (hsel : ∀ᵐ z ∂twins W (testing U b), z.1 ∈ d.good → z.2 ∈ d.good → z.1 ∉ D → z.2 ∉ D →
      z.1 ∈ d.room.self_of_nhds.safe (obs) → z.2 ∈ d.room.self_of_nhds.safe (obs) →
      d.EarlierFocusSelected hk₀ X e ν n b z.1 z.2 U g.L g.κ g.γ (Real.exp (-(g.α*(U/2/Real.exp y)))))
    (hpaid : ∀ {E : ℝ}, Real.exp (-A) ≤ E → Real.exp (-(g.κ/48*(U/Real.exp y))) ≤ E →
      d.FocusUniform y hk₀ X ν n x b U δ₀ δ (Room.focusedExponent m) E a g Z) :
    d.FocusTwins e hk₀ X ν n p x b U
      (earlierDecayFloor (focusExponent γ g.α α δ g.κ n) A (U/Real.exp y)) Z G L C₀ (max C C') D D' := by
  let ξ₀ := max 0 (historyExponent m+22)
  have hξ : 22 ≤ ξ₀ := (by linarith only [historyExponent_nonneg m] :
    22 ≤ historyExponent m + 22).trans (le_max_right _ _)
  obtain ⟨hR,hT,hE,hE',he,hd,hc,hw₁,hw₂,he'⟩ :=
    earlier_focus_decay hγ g.hα hα hδ g.hκ (Real.exp_pos _) hξ s.pos.le hV
  obtain ⟨V,hV',hv⟩ := hpaid he he'
  have hm := d.room.self_of_nhds.safe_meas e.bound
  refine ⟨V,hV',?_⟩
  filter_upwards [hv,ae_restrict_mem (hm.prod hm),ae_restrict_of_ae hsel,
    ae_restrict_of_ae hw,ae_restrict_of_ae (hp b hD)]
    with z hv hz hs hw hp h₁ h₂ h₃ h₄ h₅ h₆
  have hr : d.RateGates e b z.1 z.2 U K F G L
      (earlierRateScale α ξ₀ A (U/4/Real.exp y)) ξ₀ := hp h₅ h₆ hz.1 hz.2
  exact earlier_focus_commit (hs h₁ h₂ h₃ h₄ hz.1 hz.2) p hx hA hn hu hJ hk hU hb
    hR hT hδ.le hδ₀.le hE hd hE' hc hw₁ hw₂ hg hl (hf hr) hw ht hv

#print axioms earlier_focus_twins

end Board
end Gauge
end Critical.Shield.Method.Vary