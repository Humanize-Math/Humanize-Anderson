import Critical.AnnulusFreeGradientMatched

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientMatchedTestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularGradientMatchedTestSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientMatchedTestBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

local notation "π₀" => coord (endLevel+1)
local notation "t₀" => 1/(ord:ℝ)
local notation "i₀" => level s N θ j

variable {κ Y : ℝ}

open Room (HeatedColumn column)

local notation "D₂" => Real.exp (-256*((historyExponent m+63)*A))

local notation "ε₀" => 1/N^12

open Room (ScaledEighth)


open Shot.Backheat Room
local notation "D₃" => Real.exp (-256*((historyExponent m+64)*A))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem same_column {a : Contact (ℕ → Ω) β} {t u : ℝ} (he : t = u)
    {ht : 0 < t} {hu : 0 < u} {z : ℕ → Ω} {x : UnitTorus} :
    column a z ht x = column a z hu x := by subst u; rfl

variable {d}
omit [Nonempty Ω] in
theorem ObservedPairs.gradient {t : UnitTorus} {n : ℕ} (hj : j < endIndex)
    (h : d.ObservedPairs (j:=j) hj n κ t) (hs : d.SensorPrices j n κ)
    (hp : d.PairPrices j n κ) (hc : d.CrossPrices j n κ) (hn : 2 ≤ N) (hk : 0 < κ) (hm : 6 ≤ κ*M) (ht : 0 < θ)
    (v : View (ord) N θ) (hv : v.old = (d.site hj.le).S) :
    d.RawGradient hj v t (κ/8) (gradientSize N θ) (gradientSize N θ) := by
  obtain ⟨E,hE,hμ,hz,hz'⟩ := h
  obtain ⟨F,hF,hμf,hf⟩ := hs
  obtain ⟨G,hG,hμg,hg⟩ := hp
  obtain ⟨H,hH,hμh,hcross⟩ := hc
  have hr := d.fit.pos hj.le
  have hn' : 1 ≤ N := by linarith only [hn]
  have hD : 1 ≤ gradientSize N θ := by
    unfold gradientSize localCap
    exact Real.one_le_rpow hn' (by positivity)
  have he : (t₀) = rad j := by rw [one_div,inv_order hj]
  have he' : Real.exp (-(κ/8)*(((σ₁)/16)/(rad j))) ≤ ε₀ := by
    have hu := pair_separation hr hk hn' hm
    rw [← he] at hu ⊢
    simpa only [div_eq_mul_inv,one_mul] using hu
  have hk' : (i₀) ≤ s.grid.k := (s.scheduled d.fit d.small hj.le).bound
  have hres := (h₀).resolved_safe (endLevel+1) hk'
  have ha := hn.trans d.fit.low
  unfold RawGradient
  dsimp only
  refine ⟨E ∪ F ∪ G ∪ H,((hE.union hF).union hG).union hH,?_,?_,?_⟩
  · have hb : 6*(D₃) ≤ D₂ := by
      have hh : 6 ≤ Real.exp (256*A) :=
        le_trans (by linarith only [ha]) (Real.add_one_le_exp _)
      refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring
    exact (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add hμ hμf)) hμg)) hμh).trans
      ((le_of_eq (by ring)).trans hb))
  · filter_upwards [hz,hf] with z h₁ h₂ h₃ h₄
    obtain ⟨h₅,h₆⟩ := h₁ (fun hc => h₃ (Or.inl (Or.inl (Or.inl hc)))) h₄
    obtain ⟨h₇,h₈⟩ := h₂ (fun hc => h₃ (Or.inl (Or.inl (Or.inr hc)))) h₄ h₅
    refine ⟨h₇,?_,?_⟩
    · rw [he];exact h₈ _
    intro x
    rw [he]
    have h₉ := (h₆ x).1.relax hr (show 4*(κ/8) ≤ 4*κ by linarith only [hk])
      (zero_le_one.trans hD) le_rfl
    rw [same_column (congrArg (fun r : ℝ => r/16) hv) (hu:=by linarith only [(d.site hj.le).positive])]
    exact h₉
  intro i
  let hU := (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le
  filter_upwards [hz' i,(Twin.first ν₀ hU).quasiMeasurePreserving.ae hz,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hz,
    (Twin.first ν₀ hU).quasiMeasurePreserving.ae hres,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hres,
    (Twin.first ν₀ hU).quasiMeasurePreserving.ae hf,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae hf] with z h₁ h₂ h₃ h₄ h₅ hf₁ hf₂ he₁ he₂ hs₁ hs₂ p hp
  have he₃ : z.1 ∉ E := fun hc => he₁ (Or.inl (Or.inl (Or.inl hc)))
  have he₄ : z.2 ∉ E := fun hc => he₂ (Or.inl (Or.inl (Or.inl hc)))
  obtain ⟨ha,hb⟩ := h₁ he₃ he₄ hs₁ hs₂ p hp
  obtain ⟨h₆,h₇⟩ := h₂ he₃ hs₁
  obtain ⟨h₆',h₈⟩ := h₃ he₄ hs₂
  constructor
  · intro x hx
    have h₉ := (h₇ x).2.1.agreement_unweighted (h₈ x).2.1 hn hr hk.le
      (h₇ x).2.2 (h₈ x).2.2 (ha x hx)
    have h₁₀ := h₉.relax hr le_rfl zero_le_one hD
    rw [he]
    have et : 0 < (d.site hj.le).S/16 := by linarith only [(d.site hj.le).positive]
    rw [same_column (congrArg (fun r : ℝ => r/16) hv) (hu:=et),
        same_column (congrArg (fun r : ℝ => r/16) hv) (hu:=et)]
    exact h₁₀
  intro u
  have hu₁ := (hf₁ (fun hc => he₁ (Or.inl (Or.inl (Or.inr hc)))) hs₁ h₆).1
  have hu₂ := (hf₂ (fun hc => he₂ (Or.inl (Or.inl (Or.inr hc)))) hs₂ h₆').1
  have hσ : 0 ≤ (σ₁)/16 := by
    have hlog := Real.log_nonneg hn'
    positivity
  exact hg z.1 (fun hc => he₁ (Or.inl (Or.inr hc))) z.2 (fun hc => he₂ (Or.inl (Or.inr hc)))
    (h₄ hs₁) (h₅ hs₂) h₆ _ _ _ he'
      (hcross z.1 (fun hc => he₁ (Or.inr hc)) z.2 (fun hc => he₂ (Or.inr hc))
        (h₄ hs₁) (h₅ hs₂) h₆ hu₁ hu₂ _ _ _ hσ he' (hb u))

end Board
end Gauge
end Critical.Shield.Method.Vary
