import Critical.TangentDuoPanelGeometry
import Critical.TangentDuoPanelPosted

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance routePanelPaidSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelPaidBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}


open Tangent.Match

/-- Only activated spatial positions enter the local price. -/
def PanelRates (i : ℕ) (X : Column) (v : Input) (a H : ℝ) : Prop :=
  ∀ l ∈ b.faces i, Guard ((ν₀).restrict (h.safe ((level) (i+1))))
    (h.frozen_touch l) (fun z y => ‖h.frozenVectorRate l z v (b.earlierJet (i+1) X v a l z) y‖)
    (2*((A^32)⁻¹*H))

theorem panel_column (u : b.PanelRates i X v a H) (hl : l ∈ b.faces i) (x : UnitTorus) :
    ∃ Y : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ Y z) ∧
      Even.Bound ((ν₀).restrict (h.safe ((level) (i+1)))) 128 Y (Board.fluctuation m A*(2*((A^32)⁻¹*H))) ∧
      ∀ᵐ z ∂(ν₀).restrict (h.safe ((level) (i+1))), ∀ y, dist y x ≤ A^4 * Real.sqrt (s.grid.t (l+1)) →
        |h.frozenRate l z v (b.earlierJet (i+1) X v a l z) y| ≤ Y z := by
  have ht := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (i+1)).bound
  obtain ⟨Y,hY,hmom,hy⟩ := h.frozen_mask_envelope ht v (b.earlierJet (i+1) X v a l)
    (E:=h.safe ((level) (i+1))) (S₀:=∅) (L:=2*((A^32)⁻¹*H))
    zero_lt_one (by positivity : 0 ≤ A^4) (by
      simp only [Set.diff_empty,one_mul]
      exact u l hl) x
  refine ⟨Y,hY,hmom,?_⟩
  filter_upwards [hy] with z hz
  simpa only [one_mul] using hz (by simp)

theorem panel_payment (hr : Regime C A θ) (hi : i < b.grid.part.count)
    (hh₀ : 0 ≤ H) (he : credit m * (16 * coefficient β) ≤ A)
    (u : b.PanelRates i X v a H) (x : UnitTorus) :
    ∃ Y : (ℕ → Ω) → ℕ → ℝ,
      (∀ᵐ z ∂(ν₀).restrict (h.safe ((level) (i+1))), Frozen.Reference.Active s
        (fun l => h.frozenRate l z v (b.earlierJet (i+1) X v a l z)) x
        (A^2*Real.sqrt (b.corner (i+1)).S) ((level) i) ((level) (i+1)) (Y z)) ∧
      Even.Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128
        (fun z => (b.corner (i+1)).S * Room.payment s ((level) i) ((level) (i+1)) (Y z))
        (Board.reserve A H/2 / coefficient β) := by
  let t := b.faces i
  let u₀ := b.corner (i+1)
  have hm' := fun l (hl : l ∈ t) => b.panel_column u hl x
  choose! Y hY hmom hY' using hm'
  refine ⟨fun z i => Y i z,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun l => ae_all_iff.mpr (hY' l))] with z hz
    intro l hl
    refine ⟨hY l hl z,?_⟩
    intro y hy
    refine hz l hl y (hy.trans ?_)
    have ht := (Real.sqrt_pos.mpr (s.grid.pos (l+1))).le
    have hx : A^2*A+1/10 ≤ A^4 := by
      have h₀' : 2 ≤ A := by linarith only [s.large]
      have h₁ := one_le_pow₀ (n:=3) (by linarith only [h₀'] : 1 ≤ A)
      linarith only [h₁,mul_le_mul_of_nonneg_right h₀' (by linarith only [h₁] : 0 ≤ A^3)]
    have hrad := b.faces_radius hr hi hl
    refine (add_le_add (mul_le_mul_of_nonneg_left hrad (sq_nonneg _))
      le_rfl).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hx ht)
  let V (l : ℕ) := u₀.S * Shot.priceAt s l
  have h₀' := fluctuation_nn m A
  have hM := q.setup.nonneg
  have hp' := u₀.positive
  let T (l : ℕ) z := V l * Y l z
  have ht (l) (hl : l ∈ t) : Even.Bound ((ν₀).restrict (h.safe ((level) (i+1)))) 128 (T l)
      (q.setup.M*A^2*(Board.fluctuation m A*(2*((A^32)⁻¹*H)))) := by
    have hp₁ := s.grid.pos (l+1)
    have hv : 0 ≤ V l := by unfold V Shot.priceAt; positivity
    have hz := (hmom l hl).scale (V l)
    rw [Real.norm_of_nonneg hv] at hz
    refine hz.mono ?_
    have hrad := b.faces_cost hr hi hl
    exact mul_le_mul_of_nonneg_right hrad (by positivity)
  have hh' := (Even.Bound.uniform_sum (by decide) t ht).mono
    ((mul_le_mul_of_nonneg_right (b.faces_count i) (by positivity)).trans
      (credit_limit m hh₀ hr.ready.large le_rfl he))
  convert hh'.capped using 1
  funext z
  simp only [Room.payment,Finset.mul_sum,V,T,u₀,t,faces,mul_assoc]



private theorem absorb_panel_edge {A c ε H : ℝ} (ha : 4 ≤ A) (he : 0 < ε)
    (ht : (c+17)/ε ≤ A) (hH : 0 ≤ H) :
    Real.exp (-(ε*A^2)) * ((Real.exp (c*A)*H + Real.exp (c*A)*H) +
      (Real.exp (c*A)*H + Real.exp (c*A)*H)) ≤ Real.exp (-(16:ℝ)*A)*H := by
  have hh : 4 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hi : 0 < A := by linarith only [ha]
  refine le_trans (b:=(4 * (Real.exp (-(ε*A^2))*Real.exp (c*A)))*H) (le_of_eq (by ring)) ?_
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_) hH
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) hi.le]


private theorem sum_panel_cost {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {f g : Z → ℝ} {a b e : ℝ} {T : Z → ℂ}
    (hf : Even.Capped μ 128 f e) (hg : Even.Capped μ 128 g (H/2/b))
    (ha : 0 ≤ a) (hb : 0 < b) (he : a*e ≤ H/2)
    (h : ∀ᵐ z ∂μ, ‖T z‖ ≤ a*f z + b*g z) :
    Even.Capped μ 128 T H := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  have hx := (hF.scale a).add (hG.scale b) (by decide)
  rw [Real.norm_of_nonneg ha,Real.norm_of_nonneg hb.le,mul_div_cancel₀ _ hb.ne'] at hx
  have hy : Even.Capped μ 128 T (a*e+H/2) := by
    refine ⟨_,hx,?_⟩
    filter_upwards [hf,hg,h] with z h₁ h₂ h₃
    exact h₃.trans (add_le_add (mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) h₁) ha) (mul_le_mul_of_nonneg_left
        (le_trans (le_abs_self _) h₂) hb.le))
  exact hy.mono (by linarith only [he])


theorem panel_jump (hd : DecisionJets W φ m B)
    (hj : ∀ l ≤ s.grid.k, ∀ z, h.jet v s.surface l z = h.frozenJet v s.surface l z)
    (hr : Regime C A θ) (hi : i < b.grid.part.count)
    (hh : 0 ≤ H) (hV : b.EarlierSize (i+1) X v a H c)
    (he : credit m * (16 * coefficient β) ≤ A)
    (hc : 64*(Reading.pulseCost/β) ≤ A)
    {ξ : ℝ} (hξ : 0 < ξ) (hu : (c+17)/ξ ≤ A)
    (hedge : ∀ z x, Edge (b.corner (i+1)) z x
      (A^2*Real.sqrt (b.corner (i+1)).S) (Real.exp (-(ξ*A^2))))
    (hm : b.PanelRates i X v a H) (p : Ends) :
    Even.Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128
      (fun z => Reading.jump (b.corner (i+1)) z
        (b.earlierJet (i+1) X v a ((level) (i+1)) z -
        b.earlierJet (i+1) X v a ((level) i) z) p) (Board.reserve A H) := by
  let Z := fun z l => b.earlierJet (i+1) X v a l z
  let E := Real.exp (-(ξ*A^2))
  have he₀ := (Real.exp_pos (-(ξ*A^2))).le
  have he₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h₀ := (s.flat_shot b.grid i).bound
  have h₁ := (s.flat_shot b.grid (i+1)).bound
  have he' : Even.Capped (ν₀) 128
      (fun z => ‖Z z ((level) (i+1)) - Z z ((level) i)‖ * E)
      (Real.exp (-(16:ℝ)*A)*H) := by
    refine (((hV.2 _ h₁).sub (hV.2 _ h₀) (by decide)).weighted he₀ ?_).mono ?_
    · filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) he₀),mul_comm]
    · convert absorb_panel_edge (by linarith only [s.large] : 4 ≤ A) hξ hu hh using 1
      ring
  obtain ⟨Y,hY,hY'⟩ := b.panel_payment hr hi hh he hm p.2
  have hh' : H ≤ Real.exp (13*A)*H :=
    le_mul_of_one_le_left hh (Real.one_le_exp_iff.mpr (by linarith only [s.pos]))
  have hdep : 0 ≤ 4*(Reading.pulseCost/β) := mul_nonneg (by norm_num)
    (div_nonneg Reading.pulseCost_nn q.beta.le)
  refine sum_panel_cost (he'.mono_measure Measure.restrict_le_self) hY' hdep (coefficient_pos q.beta)
    (far_charge q.beta hc hr.ready.large le_rfl hh hh') ?_
  have hfollow := b.posted_follows (i:=(level) i) (k:=i+1) hd hj X a h₁ (fun l hl => b.posted_off X hl)
  filter_upwards [hfollow,hY] with z hz hA
  refine (frozen_patch_jump (b.corner (i+1)) z p (Z z) (b.corner_small (i+1))
    (b.terminal_levels (Nat.le_succ i)) hA (hedge z p.2) hz).trans ?_
  exact patch_split q.beta (b.corner (i+1)).positive.le (b.corner_small (i+1))
    (norm_nonneg _) he₀ he₁
    (Finset.sum_nonneg fun l hl => mul_nonneg (div_nonneg q.setup.nonneg (s.grid.pos _).le) (hA l hl).1)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

