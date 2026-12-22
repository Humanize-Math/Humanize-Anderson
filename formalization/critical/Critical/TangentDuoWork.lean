import Critical.TangentDuoLayers

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoWorkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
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
local instance duoWorkSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoWorkBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)

theorem earlier_trace_remote (u₀ : s.Shot y) (hi : (head₁) < s.grid.k)
    (hV : b.EarlierSize k X v a H c) (hH : 0 < H)
    {r κ Y T : ℝ} (hh : b.EarlierTest k X v a u₀ H c r Y κ R)
    {x y₁ : UnitTorus} (hxy : R/240 ≤ dist x y₁)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀}
    (hF : ∀ z, LocalLeg (warm_pos (h.contact u₀.bound u₀.arc).positive) (F z) x r κ (T/(h.contact u₀.bound u₀.arc).S^2))
    (hG : ∀ z, LocalLeg (warm_pos (h.contact u₀.bound u₀.arc).positive) (G z) y₁ r κ (T/(h.contact u₀.bound u₀.arc).S^2)) :
    Capped ((ν₀).restrict (h.safe (head₁))) 128 (b.earlierRead k X v a u₀ F G)
      (legCost hκ T r (h.contact u₀.bound u₀.arc).S Y R) := by
  obtain ⟨L,E,hb,hfee⟩ := hh.price
  let o := h.contact u₀.bound u₀.arc
  have hp := o.positive
  have hL : 0 ≤ L := zero_le_one.trans hb.large
  have hh' := b.earlier_remote u₀ hi hV hH hb hh.row hh.diameter
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ 4 by norm_num) (mul_nonneg (Real.exp_pos _).le hH.le)))
      (by positivity)).trans hfee)
    hxy hκ hr hu (div_nonneg hT (sq_nonneg _))
    (F:=F) (G:=G) (.of_forall hF) (.of_forall hG)
  have he : o.base^2 ≤ o.S^2 := by
    apply pow_le_pow_left₀ o.base_pos.le
    rw [o.base_eq]
    linarith only [Real.add_one_le_exp (-o.S)]
  exact (scale_result hp he hh').mono (legCost_one hp hr hκ hh.row.nonneg T R)

theorem earlier_trace_nearby (hd : DecisionJets W φ m B)
    (u₀ : s.Shot y) (hi : (head₁) ≤ l) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hw : A ≤ -w.1) (hk : (level) k ≤ l) (hθ : 0 < θ)
    (hφ : 2*φ.radius ≤ (r₁)) (hm' : m.d.φ.radius ≤ (r₁)) (ha' : m.dependency ≤ A)
    (hR' : 80*(r₁)*Real.exp t ≤ R)
    (hV : b.EarlierSize k X v a H c) (hH : 0 < H)
    {r κ Y T : ℝ} (hh : b.EarlierTest k X v a u₀ H c r Y κ R)
    {x y₁ : UnitTorus} (hxy : dist x y₁ ≤ R/240)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀} {Q : Set Z₀} (hQ : Q ⊆ h.safe l)
    (hF : ∀ z, LocalLeg (warm_pos (h.contact u₀.bound u₀.arc).positive) (F z) x r κ (T/(h.contact u₀.bound u₀.arc).S^2))
    (hG : ∀ z, LocalLeg (warm_pos (h.contact u₀.bound u₀.arc).positive) (G z) y₁ r κ (T/(h.contact u₀.bound u₀.arc).S^2))
    (hF' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (h.contact u₀.bound u₀.arc).positive) (F z.1 - F z.2) x r κ (T/(h.contact u₀.bound u₀.arc).S^2 * quietRate κ R r))
    (hG' : ∀ᵐ z ∂(twins W (testing R x)).restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (h.contact u₀.bound u₀.arc).positive) (G z.1 - G z.2) y₁ r κ (T/(h.contact u₀.bound u₀.arc).S^2 * quietRate κ R r)) :
    Capped ((twins W (testing R x)).restrict (Q ×ˢ Q)) 128
      (fun z => b.earlierRead k X v a u₀ F G z.1 - b.earlierRead k X v a u₀ F G z.2)
      (2*legCost hκ T r (h.contact u₀.bound u₀.arc).S Y R) := by
  obtain ⟨L,E,hb,hfee⟩ := hh.price
  let o := h.contact u₀.bound u₀.arc
  have hp := o.positive
  have hq := b.earlier_nearby hd u₀ hi hl ht hw hk hθ hφ hm' ha' hR' hV hH hb hh.row
    hh.diameter hfee hxy hκ hr hu (div_nonneg hT (sq_nonneg _)) hQ hF hG hF' hG'
  have he : o.base^2 ≤ o.S^2 := by
    apply pow_le_pow_left₀ o.base_pos.le
    rw [o.base_eq]
    linarith only [Real.add_one_le_exp (-o.S)]
  simp only [← mul_sub] at hq
  unfold earlierRead
  simp only [← mul_sub]
  exact (scale_result hp he hq).mono (legCost_two hp hr hκ T Y R).le

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
