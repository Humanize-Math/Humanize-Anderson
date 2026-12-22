import PaperAlignment.PowerGradientHilbert

/-! A common event for all prescribed radii and all directions in the full Hilbert sum. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance listGradientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus

theorem T_grad_list (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q : ℝ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0),
      ∀ l : ℕ, (l:ℝ) ≤ Real.exp A →
      ∀ (t : Fin l → ℝ) (y : ∀ i, s.Shot (t i)),
        (∀ i, t i ≤ -β*A) → (∀ i, Real.exp (-A) * φ.radius ≤ Real.exp (t i)) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        ∀ z ∉ E, ∀ i, h.HilbertJump (s.grid.firstFace (t i)) z
          (h.contact (y i).bound (y i).arc) κ (Real.exp (t i)) (x.2.1*A^χ) := by
  filter_upwards [T_grad_incoming W φ (Q+1)] with β hβ
  filter_upwards [hβ] with B hb
  obtain ⟨q,m,hg,hr⟩ := hb
  refine ⟨q,m,hg,?_⟩
  filter_upwards [hr] with R hR
  filter_upwards [hR] with J hJ
  intro χ hχ
  obtain ⟨κ,hκ,ha⟩ := hJ χ hχ
  refine ⟨κ,hκ,?_⟩
  filter_upwards [ha] with A hA
  intro s x hx hf
  obtain ⟨h,hh⟩ := hA s x hx hf
  refine ⟨h,?_⟩
  intro l hl t y ht hε
  choose E he hp hg using fun i => hh (y i) (ht i) (hε i)
  have hg₀ : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  let good := fun (z : ℕ → Ω) (i : Fin l) => h.HilbertJump (s.grid.firstFace (t i)) z
    (h.contact (y i).bound (y i).arc) κ (Real.exp (t i)) (x.2.1*A^χ)
  let F := {z | ¬ (∀ i, z ∉ E i → good z i)}
  have hF : (ν₀) F = 0 := by
    refine ae_iff.mp (ae_all_iff.mpr ?_ : ∀ᵐ z ∂ν₀, ∀ i, z ∉ E i → good z i)
    intro i
    filter_upwards [hg i _ (Nat.lt_succ_self _)] with z hz hz'
    exact h.hilbert_jump (y i).bound (Nat.lt_succ_self _) (by have := s.pos; positivity)
      (hz hz').1 (hz hz').2
  let G := toMeasurable ν₀ F
  have hG : (ν₀).real G = 0 := by simp only [Measure.real,G,measure_toMeasurable,hF,ENNReal.toReal_zero]
  refine ⟨G ∪ ⋃ i, E i,(measurableSet_toMeasurable _ _).union (MeasurableSet.iUnion he),?_,?_⟩
  · have hs := measureReal_union_le (μ:=ν₀) G (⋃ i, E i)
    rw [hG,zero_add] at hs
    refine hs.trans ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => hp i)).trans ?_))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  intro z hz i
  have hz' : z ∉ F := fun hf => hz (.inl (subset_toMeasurable _ _ hf))
  exact (not_not.mp hz') i (fun he => hz (.inr (mem_iUnion.mpr ⟨i,he⟩)))

end Room
end Gauge
end Critical.Shield.Method.Vary
