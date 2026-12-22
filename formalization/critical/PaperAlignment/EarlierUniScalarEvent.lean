import PaperAlignment.EarlierUniClipSelection
import PaperAlignment.EarlierUniClipScale

/-! One good event of prescribed exponential probability, common to every velocity and every observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniScalarEventUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall Alarm.Selection

def uniGood (d : Board s w N θ M) (Λ Λ' D D' D'' : Set (ℕ → Ω)) :=
  d.good ∩ Λᶜ ∩ Λ'ᶜ ∩ Dᶜ ∩ D'ᶜ ∩ D''ᶜ

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem uni_good_measured {Λ Λ' D D' D'' : Set (ℕ → Ω)} (hΛ : MeasurableSet Λ) (hΛ' : MeasurableSet Λ')
    (hD : MeasurableSet D) (hD' : MeasurableSet D') (hD'' : MeasurableSet D'') :
    MeasurableSet (d.uniGood Λ Λ' D D' D'') :=
  ((((d.measured.inter hΛ.compl).inter hΛ'.compl).inter hD.compl).inter hD'.compl).inter hD''.compl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem uni_good_cost {Λ Λ' D D' D'' : Set (ℕ → Ω)} {H : ℝ} (hA : 16 ≤ A)
    (hH : H+1 ≤ historyExponent m) (hh : 0 ≤ H)
    (hs : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+2+60)*A)))
    (hΛ : (ν₀).real Λ ≤ 2*Real.exp (-(H+1)*A))
    (hΛ' : (ν₀).real Λ' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A))
    (hD : (ν₀).real D ≤ 2*Real.exp (-(H+1)*A))
    (hD' : (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A))
    (hD'' : (ν₀).real D'' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A)) :
    (ν₀).real (d.uniGood Λ Λ' D D' D'')ᶜ ≤ Real.exp (-H*A) := by
  have ha : 0 ≤ A := by linarith
  have h₀' : Real.exp (-256*((historyExponent m+2+60)*A)) ≤ Real.exp (-(H+1)*A) := by
    refine Real.exp_le_exp.mpr ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hH,hh]) ha
  have hp : H+1 ≤ 5*(plateDepth (frozenExponent q m.H K)).val := by
    change H+1 ≤ 5*max 1 (256*(frozenExponent q m.H K+12))
    linarith only [hH,hh,frozenExponent_history m K,le_max_right (1:ℝ) (256*(frozenExponent q m.H K+12))]
  have h₁ : Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ≤ Real.exp (-(H+1)*A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp) ha)
  have he : 14*Real.exp (-(H+1)*A) ≤ Real.exp (-H*A) := by
    have hh₁ : 14 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,hA]
    exact (mul_le_mul_of_nonneg_right hh₁ (Real.exp_pos _).le).trans_eq
      (by rw [←Real.exp_add];congr 1;ring)
  have hs₀ : (d.uniGood Λ Λ' D D' D'')ᶜ ⊆ d.goodᶜ ∪ Λ ∪ Λ' ∪ D ∪ D' ∪ D'' := by
    unfold uniGood
    tauto_set
  have hv := (measureReal_mono hs₀).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add ((measureReal_union_le _ _).trans
          (add_le_add ((measureReal_union_le _ _).trans (add_le_add hs hΛ)) hΛ')) hD)) hD')) hD''))
  linarith only [hv,h₀',h₁,he]

variable {σ D γ η Z δ₀ P₀ B₀ δ χ D₅ K₂ H : ℝ} {a b₀ g : EarlierDrift}
variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {rule : BriefRule q hσ} {ρ c : ℕ}
variable {Λ Λ' Δ Δ' Δ'' : Set (ℕ → Ω)} {e} {d} {X : TangentV} {err : (ℕ → Ω) → ℝ}

theorem uni_good_initial (h : d.UniInitial e hσ ρ c X Λ Λ' H γ η D K₂) :
    let E := (d.uniGood Λ Λ' Δ Δ' Δ'')ᶜ
    d.UniInitial e hσ ρ c X E E H γ η D K₂ := by
  intro E
  refine ⟨h.1,?_⟩
  intro p U hu
  obtain ⟨Y,hY,hw⟩ := h.2 p hu
  refine ⟨Y,hY,?_⟩
  filter_upwards [hw] with z hz h₁ h₂ _ _
  have hx : z.1 ∈ d.uniGood Λ Λ' Δ Δ' Δ'' := not_not.mp h₁
  have hy : z.2 ∈ d.uniGood Λ Λ' Δ Δ' Δ'' := not_not.mp h₂
  exact hz hx.1.1.1.1.2 hy.1.1.1.1.2 hx.1.1.1.2 hy.1.1.1.2

theorem uni_good_twins {hk : k < endIndex}
    (h : d.UniClipTwins hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ Δ Δ' Δ'' err) :
    let E := (d.uniGood Λ Λ' Δ Δ' Δ'')ᶜ
    d.UniClipTwins hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ E E E err := by
  intro E p U hu hd
  filter_upwards [h p hu hd] with z hz _ _ h₁ h₂ _ _ _ _
  have hx : z.1 ∈ d.uniGood Λ Λ' Δ Δ' Δ'' := not_not.mp h₁
  have hy : z.2 ∈ d.uniGood Λ Λ' Δ Δ' Δ'' := not_not.mp h₂
  exact hz hx.1.1.1.1.1 hy.1.1.1.1.1 hx.1.1.2 hy.1.1.2 hx.1.2 hy.1.2 hx.2 hy.2

/-- For a fixed tangent and radius all pairs of samples in the selected
event, and all entry locations at once, admit a common earlier boundary. -/
def UniSelected (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (n c : ℕ) (Z δ₀ G : ℝ) (S : Set (ℕ → Ω)) (err : (ℕ → Ω) → ℝ) :=
  ∃ T : Set (ℕ → Ω), MeasurableSet T ∧ T ⊆ S ∧ (ν₀).real Tᶜ ≤ (ν₀).real Sᶜ ∧
  ∀ z ∈ T, ∀ z' ∈ T, ∀ p : PT, ∃ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
      let f := largePower θ (chosenPower Z) (2*n)
      Real.exp y/(⌊A⌋₊:ℝ)^f ≤ rad i ∧ rad i ≤ Real.exp y/(⌊A⌋₊:ℝ)^Z ∧
      ∀ v, v = z ∨ v = z' → d.UniVisible hi e X v uσ p g a n f c δ₀ G (err v)

theorem uni_good_selection {hk : k < endIndex}
    (hm : MeasurableSet (d.uniGood Λ Λ' Δ Δ' Δ''))
    (h : d.UniClipCommon hk e X uσ rule a n c Z δ₀ P₀ Δ Δ' err) :
    d.UniSelected hk e X uσ rule a n c Z δ₀ P₀ (d.uniGood Λ Λ' Δ Δ' Δ'') err := by
  obtain ⟨P₁,hP,hsel⟩ := h
  obtain ⟨F,hF,hmeas,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let S := d.uniGood Λ Λ' Δ Δ' Δ''
  refine ⟨S ∩ Fᶜ,hm.inter hmeas.compl,Set.inter_subset_left,?_,?_⟩
  · have hs : (S ∩ Fᶜ)ᶜ ⊆ Sᶜ ∪ F := by tauto_set
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
    have hf : (ν₀).real F = 0 := by rw [Measure.real,hnull,ENNReal.toReal_zero]
    rw [hf,add_zero]
  intro z hz z' hz'
  have hu : ∀ x ∈ S ∩ Fᶜ, P₁ x := by
    intro x hx
    by_contra ht
    exact hx.2 (hF ht)
  exact hsel z z' (hu z hz) (hu z' hz') hz.1.1.1.1.1.1 hz'.1.1.1.1.1.1
    hz.1.1.1.2 hz'.1.1.1.2 hz.1.1.2 hz'.1.1.2


end Board
end Gauge
end Critical.Shield.Method.Vary
end