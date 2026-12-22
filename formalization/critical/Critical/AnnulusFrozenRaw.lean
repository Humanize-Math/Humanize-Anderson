import Critical.AnnulusFrozenContract
import Critical.AnnulusWindowSpace

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenRawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

/-- No regularity of an abstract sample space is needed to record all
Gaussian coordinates. Equality in distribution will use finite projections. -/
abbrev Tape := ℕ → RealTorusL2 → ℝ

variable (W)

def project (z : ℕ → Ω) : Tape := fun j f => W.evaluate f (z j)

theorem project_meas : Measurable (project W) :=
  measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun f =>
    (W.measurable_evaluate f).comp (measurable_pi_apply j)

def tapeLaw : Measure Tape := (ν₀).map (project W)

instance tapeProbability : IsProbabilityMeasure (tapeLaw W) :=
  isProbabilityMeasure_map (project_meas W).aemeasurable

theorem project_law : MeasurePreserving (project W) ν₀ (tapeLaw W) :=
  ⟨project_meas W,rfl⟩

def Agrees (U : Set UnitTorus) (x y : Tape) :=
  ∀ (j : ℕ) (f : RealTorusL2), (∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ U → f z = 0) →
    x j f = y j f

def Localized (U : Set UnitTorus) (F : Tape → ℝ) :=
  ∀ x y, Agrees U x y → F x = F y

variable {F G : Tape → ℝ}

theorem Localized.raw {U : Set UnitTorus} (h : Localized U F) (hm : Measurable F) :
    Measurable[(rawInfo W U).space] (fun z => F (project W z)) := by
  classical
  let Z (z : ℕ → Ω) : Tape := fun j f =>
    if (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ U → f x = 0) then project W z j f else 0
  have he : (fun z => F (project W z)) = F ∘ Z := by
    funext z
    apply h
    intro j f hf
    exact (if_pos hf).symm
  rw [he]
  letI : MeasurableSpace (ℕ → Ω) := (rawInfo W U).space
  refine hm.comp (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun f => ?_)
  by_cases hf : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ U → f x = 0
  · simp only [Z,if_pos hf]
    exact raw_test_measurable W j hf
  · simp only [Z,if_neg hf]
    exact measurable_const

/-- A positive local decomposition before pulling it back to the original
noise space. The remainder need not have any spatial support. -/
def RawMajor (ρ : ℝ) (p : ℕ) (F : Tape → ℝ) (a b r : ℝ) : Prop :=
  Measurable F ∧ 0 ≤ a ∧
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (π : ProbabilityMeasure Λ)
    (Y : Λ → Tape → ℝ) (R : Tape → ℝ),
    Measurable R ∧ Measurable (Function.uncurry Y) ∧ (∀ t z, 0 ≤ Y t z) ∧
    (∀ t, ∃ u, Localized (Metric.closedBall u ρ) (Y t)) ∧
    (∀ t, Bound (tapeLaw W) p (Y t) a) ∧
    (∀ t, Bound (tapeLaw W) (2*p) (Y t) b) ∧ Bound (tapeLaw W) p R r ∧
    ∀ᵐ z ∂tapeLaw W, ‖F z‖ ≤ (∫ t, Y t z ∂(π : Measure Λ)) + ‖R z‖

variable {W}

theorem RawMajor.pieces (h : RawMajor W ρ p F a b r) :
    Pieces W ρ p (fun z => F (project W z)) a b r := by
  obtain ⟨_,_,Λ,m,π,Z,R,_,hZ,hz,hl,h₁,h₂,hR,he⟩ := h
  letI : MeasurableSpace Λ := m
  have hu := project_law W
  have hi : Measurable (Function.uncurry (fun t z => Z t (project W z))) := by
    exact hZ.comp (measurable_fst.prodMk (hu.measurable.comp measurable_snd))
  have hk (t : Λ) : Measurable (Z t) := hZ.comp measurable_prodMk_left
  refine ⟨Λ,m,π,fun t z => Z t (project W z),fun z => ‖R (project W z)‖,
    hi,fun t _ => hz t _,?_,fun t => (h₁ t).lift (project W) hu,
    fun t => (h₂ t).lift (project W) hu,hR.norm.lift (project W) hu,?_⟩
  · intro t
    obtain ⟨x,hx⟩ := hl t
    exact ⟨x,hx.raw W (hk t)⟩
  filter_upwards [hu.quasiMeasurePreserving.ae he] with z hz
  exact hz

theorem RawMajor.bound (h : RawMajor W ρ p F a b r) (hp : p ≠ 0) :
    Bound (tapeLaw W) p F (a+r) := by
  obtain ⟨hm,ha,Λ,m,π,Z,R,_,hZ,_,_,h₁,_,hR,he⟩ := h
  letI : MeasurableSpace Λ := m
  have hu := Bound.sections (F := fun u : Tape × Λ => Z u.2 u.1)
    (ρ := (π : Measure Λ)) hp ha (hZ.comp measurable_swap).aestronglyMeasurable h₁
  exact ((hu.avg hp).add hR.norm hp).major hm.aestronglyMeasurable
    (he.mono fun _ hz => hz.trans (le_abs_self _))

theorem RawMajor.major (h : RawMajor W ρ p F a b r) (hm : Measurable G)
    (he : ∀ᵐ z ∂tapeLaw W, ‖G z‖ ≤ ‖F z‖) : RawMajor W ρ p G a b r := by
  obtain ⟨_,ha,Λ,m,π,Z,R,u,v,w,l,h₁,h₂,hR,hi⟩ := h
  exact ⟨hm,ha,Λ,m,π,Z,R,u,v,w,l,h₁,h₂,hR,(he.and hi).mono fun _ hz => hz.1.trans hz.2⟩

end Pieces
end Critical.Tangent.Even
