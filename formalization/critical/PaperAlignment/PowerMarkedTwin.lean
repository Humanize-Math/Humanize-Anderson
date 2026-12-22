import PaperAlignment.PowerMarkedJoint
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedTwinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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

/-- Simultaneous physical gradients and their frozen, two-sample comparison.
The index zero on the compared gradient keeps the initial white-noise
variation and freezes the earlier amplitude variations. On the first arc
the compared gradient is the entire gradient. -/
theorem T_gradloc_frozen (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q : ℝ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0),
      ∀ l : ℕ, (l:ℝ) ≤ Real.exp A →
      ∀ (t : Fin l → ℝ) (y : ∀ i, MarkSite s (t i)),
        (∀ i, t i ≤ -β*A) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        (∀ z ∉ E, ∀ i, h.FaceGradient (y i) z κ (x.2.1*A^χ)) ∧
        ∀ z ∉ E, ∀ z' ∉ E, ∀ i,
          let a := h.contact (y i).bound (y i).arc
          let r := Real.exp (t i)
          ∀ (p : Atom) (M : ℝ), 0 ≤ M → dist p.1 p.2 ≤ M*r/8 →
            h.sharedTape (y i).k z z' p.1 (M*r) →
            ∀ e : ℂ →L[ℝ] ℝ, ‖e‖ ≤ 1 →
              ‖h.markedGradient 0 z a p e - h.markedGradient 0 z' a p e‖ ≤
                x.2.1 * A^χ * Real.exp (-(γ*M)) := by
  filter_upwards [T_grad_joint_one W φ (Q+1)] with β hβ
  filter_upwards [hβ] with B hb
  obtain ⟨q,m,hg,hr⟩ := hb
  refine ⟨q,m,hg,?_⟩
  filter_upwards [hr] with R hR
  filter_upwards [hR] with J hJ
  intro χ hχ
  obtain ⟨κ,γ,b,C,θ,hκ,hγ,hb,ha⟩ := hJ χ hχ
  refine ⟨κ,γ,hκ,hγ,?_⟩
  filter_upwards [ha] with A hA
  intro s x hx hf
  obtain ⟨h,hh⟩ := hA.2 s x hx hf
  refine ⟨h,?_⟩
  intro l hl t y ht
  choose E he hp hg using fun i => hh (y i) (ht i)
  have hg₀ : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  let good := fun (z : ℕ → Ω) (i : Fin l) => h.FaceGradient (y i) z κ (x.2.1*A^χ) ∧
    h.SeedSample (y i) z b (gradientSize A θ) C γ
  let F := {z | ¬ (∀ i, z ∉ E i → good z i)}
  have hF : (ν₀) F = 0 := by
    refine ae_iff.mp (ae_all_iff.mpr ?_ : ∀ᵐ z ∂ν₀, ∀ i, z ∉ E i → good z i)
    intro i
    filter_upwards [hg i _ (Nat.lt_succ_self _),
      h.physical_line_derivative (y i).bound (y i).arc] with z hz hd hz'
    have hG : 0 ≤ x.2.1*A^χ := by have := s.pos; positivity
    have hu := h.hilbert_marked (y i).bound (Nat.lt_succ_self _) hG (hz hz').1 (hz hz').2.1
    refine ⟨?_,(hz hz').2.2⟩
    intro p e he g
    refine ⟨(hd 0 p).1,?_,hu.response hG p e he⟩
    intro u
    dsimp only [g]
    rw [marked_pair]
    exact e.hasFDerivAt.comp_hasDerivAt 0 (hd u p).2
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
  have hall (z : ℕ → Ω) (hz : z ∉ G ∪ ⋃ i, E i) (i : Fin l) : good z i := by
    have hz' : z ∉ F := fun hf => hz (.inl (subset_toMeasurable _ _ hf))
    exact (not_not.mp hz') i (fun he => hz (.inr (mem_iUnion.mpr ⟨i,he⟩)))
  refine ⟨fun z hz i => (hall z hz i).1,?_⟩
  intro z hz z' hz' i a r p M hm hx hs e he
  have hp := s.pos
  have hh := SeedSample.compare hb hγ (by positivity) hA.1 (hall z hz i).2
    (hall z' hz' i).2 p M hm hx hs e he
  simpa only [abs_of_pos hg₀] using hh




end Room
end Gauge
end Critical.Shield.Method.Vary

